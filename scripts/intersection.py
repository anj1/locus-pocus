#!/usr/bin/env python3
"""Compute and Lean-check a real intersection of two sparse polynomials."""
import argparse
import itertools
import json
import math
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from fractions import Fraction
from functools import partial
from typing import Callable
from pathlib import Path

from univariate import ROOT, definite_quadratic, derivative, evaluate, exact
from univariate import expression, gcd, generate, mul, poly, polynomial, rat, split_intervals


ORIGIN = (0, 0, 0)
UNITS = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


GENERATED_OPTIONS = """set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
"""


def read_equation(rows):
    if not isinstance(rows, list):
        raise ValueError('each equation must be a list of [x exponent, y exponent, z exponent, coefficient]')
    result = {}
    for row in rows:
        if not isinstance(row, list) or len(row) != 4:
            raise ValueError('expected four entries per term')
        powers = tuple(row[:3])
        if any(type(p) is not int or p < 0 for p in powers) or sum(powers) > 4:
            raise ValueError('exponents must be nonnegative and have total degree at most four')
        if type(row[3]) not in (int, str, Fraction):
            raise ValueError('expected a rational coefficient')
        result[powers] = result.get(powers, 0) + Fraction(row[3])
    return {p: c for p, c in result.items() if c}


def factors_as_equation(factor):
    return {p: c for p, c in zip([ORIGIN, *UNITS], factor) if c}


def affine_division(f, a):
    divisor = factors_as_equation(a)
    top = max(divisor)
    remainder, quotient = f.copy(), {}
    while remainder:
        term = max(remainder)
        exp = tuple(i-j for i, j in zip(term, top))
        if min(exp) < 0:
            return None
        c = remainder[term]/divisor[top]
        quotient[exp] = c
        for p, d in divisor.items():
            k = tuple(i+j for i, j in zip(p, exp))
            value = remainder.get(k, 0) - c*d
            if value:
                remainder[k] = value
            else:
                remainder.pop(k, None)
    return quotient


def rational_roots(f):
    """Recover candidate rational roots from isolating intervals and the leading coefficient."""
    simple = exact(f, gcd(f, derivative(f)))
    _, segments = split_intervals(simple, [], [])
    denominator = math.lcm(*(c.denominator for c in f))
    limit = abs(int(f[-1]*denominator))
    tolerance = Fraction(1, limit**2)
    roots = []
    for l, h, has_root in segments:
        if not has_root:
            continue
        left = evaluate(simple, l)
        while h-l >= tolerance:
            mid = (l+h)/2
            value = evaluate(simple, mid)
            if value == 0:
                l = h = mid
                break
            if left*value > 0:
                l, left = mid, value
            else:
                h = mid
        candidate = ((l+h)/2).limit_denominator(limit)
        if not evaluate(f, candidate):
            roots.append(candidate)
    return roots


def restrict_line(f, direction, offset):
    result = [Fraction(0)] * (1 + max(map(sum, f)))
    for p, c in f.items():
        term = (c,)
        for k, a, b in zip(p, offset, direction):
            for _ in range(k):
                term = mul(term, poly([a, b]))
        for i, coefficient in enumerate(term):
            result[i] += coefficient
    return poly(result)


def affine_factors(f):
    if not f:
        return [[0, 0, 0, 0]]
    if max(map(sum, f)) <= 1:
        return [[f.get(p, 0) for p in (ORIGIN, *UNITS)]]
    degree = max(map(sum, f))
    for t in itertools.count():
        v = (1, t, t**(degree+1))
        origin_line = restrict_line(f, v, ORIGIN)
        if len(origin_line) == degree+1:
            break
    roots = rational_roots(origin_line)
    if not roots:
        return None
    y_roots = rational_roots(restrict_line(f, v, UNITS[1]))
    z_roots = rational_roots(restrict_line(f, v, UNITS[2]))
    factors = []
    for r, y, z in itertools.product(roots, y_roots, z_roots):
        dy, dz = y-r, z-r
        a = [-r, 1+dy*v[1]+dz*v[2], -dy, -dz]
        quotient = affine_division(f, a)
        while quotient is not None:
            factors.append(a)
            f = quotient
            if max(map(sum, f)) <= 1:
                rest = affine_factors(f)
                return factors + ([] if rest == [[1, 0, 0, 0]] else rest)
            quotient = affine_division(f, a)
    return None


def sparse_expression(f, coordinates):
    return ' + '.join(' * '.join([rat(c), *[
        f'({a})^{k}' for a, k in zip(coordinates, powers) if k
    ]]) for powers, c in sorted(f.items())) or '0'


def system_def(equations, coordinates, space):
    return '\n'.join(f'noncomputable def input{i} (p : {space}) : ℝ := {sparse_expression(f, coordinates)}'
                     for i, f in enumerate(equations))


def affine_source(equations, factors):
    factors_literal = ', '.join('[' + ', '.join(
        f'((({rat(c)}, {rat(x)}), {rat(y)}), {rat(z)})' for c, x, y, z in fs) + ']' for fs in factors)
    proofs = '\n'.join(f'''
theorem input{i}_factor (p : Fin 3 → ℝ) :
    productEval ((factors.get ⟨{i}, by decide⟩).map (Extension.aff (Rat.castHom ℝ)))
      (Geometry.coords p) = input{i} p := by
  norm_num [factors, input{i}, productEval, Extension.aff, Aff.eval, Geometry.coords]
  <;> ring
''' for i in range(2))
    return f"""import CertifiedTopology.IntersectionIO

{GENERATED_OPTIONS}
open CertifiedTopology CertifiedTopology.TopologyArtifact

namespace CertifiedIntersection

{system_def(equations, ['p 0', 'p 1', 'p 2'], 'Fin 3 → ℝ')}
def factors : List (Product ℚ 3) := [{factors_literal}]
{proofs}
def artifact := AffineTopology.solveFactors factors

def locus : Set (Fin 3 → ℝ) := {{p | input0 p = 0 ∧ input1 p = 0}}

theorem certified : Valid artifact (Geometry.carrier ∘ Extension.cell (Rat.castHom ℝ)) locus := by
  have eq : AffineTopology.realLocus (Rat.castHom ℝ) factors = locus := by
    ext p
    have h₀ := input0_factor p
    have h₁ := input1_factor p
    simp only [AffineTopology.realLocus, locus, Set.mem_ofPred_eq, factors, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    exact and_congr (congrArg (· = 0) h₀).to_iff (congrArg (· = 0) h₁).to_iff
  rw [← eq]
  exact AffineTopology.solveFactors_correct (Rat.castHom ℝ) Rat.cast_strictMono factors

end CertifiedIntersection

def main : IO Unit :=
  IO.println (CertifiedIntersection.artifact.toJson affine3Json).compress
"""


@dataclass
class GraphReduction:
    index: int
    axes: tuple
    multiple: Fraction
    graph: list
    center: tuple
    radicand: tuple
    graph_scale: Fraction
    height_scale: Fraction
    power: int


def add_term(f, powers, c):
    v = f.get(powers, 0) + c
    if v:
        f[powers] = v
    else:
        f.pop(powers, None)


def multiply_sparse(f, g):
    result = {}
    for p, c in f.items():
        for q, d in g.items():
            add_term(result, tuple(x+y for x, y in zip(p,q)), c*d)
    return result


def height_coefficients(terms):
    result = [[] for _ in range(1+max((z for _, z in terms), default=0))]
    for (x,z), c in terms.items():
        result[z].extend([0]*max(0, x+1-len(result[z])))
        result[z][x] = c
    return [poly(p) for p in result]


def graph_reductions(equations):
    for i in range(2):
        first, other = equations[i], equations[1-i]
        for y in range(3):
            # A constant linear pivot may be present or exposed by subtraction.
            obstructions = [p for p in first if p[y] and p != UNITS[y]]
            multiples = [Fraction(0)]
            if obstructions and obstructions[0] in other:
                p = obstructions[0]
                multiples.append(first[p]/other[p])
            for multiple in multiples:
                equation = first.copy()
                for powers, c in other.items():
                    add_term(equation, powers, -multiple*c)
                a = equation.get(UNITS[y], 0)
                if not a or any(p[y] and p != UNITS[y] for p in equation):
                    continue
                for z in range(3):
                    if z == y:
                        continue
                    x = 3-y-z
                    graph = {(p[x], p[z]): -c/a for p, c in equation.items() if p != UNITS[y]}
                    powers_of_graph = [{(0, 0): Fraction(1)}]
                    for _ in range(max((p[y] for p in other), default=0)):
                        powers_of_graph.append(multiply_sparse(powers_of_graph[-1], graph))
                    value = {}
                    for p, c in other.items():
                        for (j,k), value_coefficient in powers_of_graph[p[y]].items():
                            add_term(value, (j+p[x], k+p[z]), c*value_coefficient)
                    coeffs = height_coefficients(value)
                    if len(coeffs) == 3 and len(coeffs[2]) == 1:
                        c, b, (scale,) = coeffs
                        center = poly(-v/(2*scale) for v in b)
                        square = mul(center, center)
                        radicand = poly((square[j] if j < len(square) else 0) -
                                        (c[j]/scale if j < len(c) else 0)
                                        for j in range(max(len(square), len(c))))
                        yield GraphReduction(i, (x,y,z), multiple, height_coefficients(graph),
                                              center, radicand, a, scale, 2)
                    if len(coeffs) == 5 and len(coeffs[4]) == 1:
                        c, b, square_coeff, cube_coeff, (scale,) = coeffs
                        center = poly(-v/(4*scale) for v in cube_coeff)
                        square = mul(center, center)
                        if (square_coeff != poly(6*scale*v for v in square)
                                or b != poly(-4*scale*v for v in mul(square, center))):
                            continue
                        fourth = mul(square, square)
                        radicand = poly((fourth[j] if j < len(fourth) else 0) -
                                        (c[j]/scale if j < len(c) else 0)
                                        for j in range(max(len(fourth), len(c))))
                        yield GraphReduction(i, (x,y,z), multiple, height_coefficients(graph),
                                              center, radicand, a, scale, 4)
                    if len(coeffs) == 2 and len(coeffs[1]) == 1:
                        c, (scale,) = coeffs
                        yield GraphReduction(i, (x,y,z), multiple, height_coefficients(graph),
                                              poly(-v/scale for v in c), (), a, scale, 1)


def bipoly(coefficients):
    terms = []
    for n, c in enumerate(coefficients):
        if c:
            term = f'C ({polynomial(c)} : Polynomial ℝ)'
            terms.append(f'{term} * X^{n}' if n else term)
    return '(' + (' + '.join(terms) or '0') + ' : Plane.BiPoly ℝ)'


def base_row_source(rows):
    cells = [row['cell'] for row in rows]
    section_count = (len(cells) - 1) // 2

    def row_shape(row, root):
        if 'section' in row:
            return f'.sectionAt ({root(row["section"])})'
        bounds = ('none' if k is None else f'(some ({root(k)}))' for k in row['sector'])
        return '.sector ' + ' '.join(bounds)

    codes = ', '.join(row_shape(cell, str) for cell in cells)
    shapes = [row_shape(cell, lambda k: f'box{k}.root') for cell in cells]
    neighbors = [[i] if i % 2 else [j for j in (i, i - 1, i + 1) if 0 <= j < len(cells)]
                 for i in range(len(cells))]
    neighbor_lists = ', '.join(f'[{", ".join(map(str, ns))}]' for ns in neighbors)
    closures = []
    for i, (cell, ns) in enumerate(zip(cells, neighbors, strict=True)):
        union = '∅'
        for j in reversed(ns):
            union = f'Plane.strip ({shapes[j]}) ∪ ({union})'
        closures.append(f'  · change closure (Plane.strip ({shapes[i]})) = {union}')
        if 'section' in cell:
            closures.append('    simp [PowerGraph.strip_section]')
            continue
        low, high = cell['sector']
        if low is None and high is None:
            closures.append('    simp [PowerGraph.strip_unbounded]')
            continue
        if low is not None and high is not None:
            closures.extend([
                f'    have h : row{i}.witness ∈ Plane.strip ({shapes[i]}) := row{i}.inside',
                '    rw [PowerGraph.strip_bounded] at h',
                '    rw [PowerGraph.strip_bounded, closure_Ioo (h.1.trans h.2).ne]',
            ])
        elif low is None:
            closures.append('    rw [PowerGraph.strip_upper, closure_Iio]')
        else:
            closures.append('    rw [PowerGraph.strip_lower, closure_Ioi]')
        closures.extend([
            '    ext t',
            '    simp only [PowerGraph.strip_section, PowerGraph.strip_bounded, PowerGraph.strip_lower,',
            '      PowerGraph.strip_upper, mem_union, mem_Icc, mem_Iic, mem_Ici, mem_Ioo,',
            '      mem_Iio, mem_Ioi, mem_singleton_iff, mem_empty_iff_false, or_false]',
            '    grind',
        ])

    nonempty = '\n'.join(f'  · exact ⟨row{i}.witness, row{i}.inside⟩' for i in range(len(cells)))
    return f"""def incident (i j : Fin signs.length) : Bool :=
  decide (i = j ∨ i.val % 2 = 0 ∧ j.val % 2 = 1 ∧
    (i.val + 1 = j.val ∨ j.val + 1 = i.val))

private def codes : List (Slice (Fin {section_count})) := [{codes}]
private def code (i : Fin signs.length) : Slice (Fin {section_count}) :=
  codes.get ⟨i.val, i.isLt⟩

private noncomputable def cut (i : Fin {section_count}) : ℝ := cuts.get ⟨i.val, i.isLt⟩
noncomputable def shape (i : Fin signs.length) : Slice ℝ := PowerGraph.mapSlice cut (code i)

private theorem shape_injective : Function.Injective shape := by
  have hn : cuts.Nodup := cutTable.sorted.nodup
  have hcut : Function.Injective cut := fun i j h =>
    Fin.ext (congrArg Fin.val (hn.get_inj_iff.mp h))
  have hncode : codes.Nodup := by decide
  have hcode : Function.Injective code := fun i j h =>
    Fin.ext (congrArg Fin.val (hncode.get_inj_iff.mp h))
  exact (PowerGraph.mapSlice_injective hcut).comp hcode

private theorem shape_nonempty (i : Fin signs.length) : (Plane.strip (shape i)).Nonempty := by
  fin_cases i
{nonempty}

private def neighbors (i : Fin signs.length) : List (Fin signs.length) :=
  ([{neighbor_lists}] : List (List (Fin {len(cells)}))).getD i.val []

private theorem incident_rows :
    ∀ i j : Fin signs.length, incident i j = true ↔ j ∈ neighbors i := by decide

private theorem closure_rows (i : Fin signs.length) :
    closure (Plane.strip (shape i)) = PowerGraph.stripUnion shape (neighbors i) := by
  fin_cases i
{chr(10).join(closures)}

private theorem incident_correct (i j : Fin signs.length) (t : ℝ)
    (ht : t ∈ Plane.strip (shape j)) :
    incident i j = true ↔ t ∈ closure (Plane.strip (shape i)) := by
  rw [incident_rows]
  exact PowerGraph.frontier_of_cover diagram shape neighbors shape_injective rfl closure_rows i j t ht

"""

def graph_source(equations, reduction, tests=None):
    i = reduction.index
    x, y, z = reduction.axes
    graph, center, radicand = reduction.graph, reduction.center, reduction.radicand
    a, scale = reduction.graph_scale, reduction.height_scale
    source, rows = generate(tests if tests is not None else [radicand])
    source = source.replace('import CertifiedTopology.Isolation',
                            'import CertifiedTopology.PowerGraph\nimport CertifiedTopology.IntersectionIO\n\n'
                            + GENERATED_OPTIONS + 'set_option maxHeartbeats 0\n')
    sign_literal = ', '.join({-1: '.below', 0: '.on', 1: '.above'}[r['signs'][0]] for r in rows)
    coords = ['']*3
    for k, coordinate in [(x, 'p.1.1'), (y, 'p.1.2'), (z, 'p.2')]:
        coords[k] = coordinate
    gpoly = bipoly(graph)
    cpoly = f'({polynomial(center)} : Polynomial ℝ)'
    substituted = '((t, Plane.value q.graph (t,h)),h)'
    if reduction.power == 1:
        normalized = f'{rat(scale)} * (h - q.center.eval t)'
        height_equiv = ('rw [mul_eq_zero, show q.radicand.eval t = 0 by simp [q, p0]]\n'
                        '    norm_num [q, Equation.power, pow_eq_zero_iff]')
    else:
        normalized = f'{rat(scale)} * (q.power (h - q.center.eval t) - q.radicand.eval t)'
        height_equiv = 'rw [mul_eq_zero]; norm_num; exact sub_eq_zero'
    if tests is None:
        table = ""
        base_constructor = "Base.ofDiagram diagram signs shape shape_injective rfl"
        layout_name, locus_name, theorem_name = 'artifact', 'locus', 'certified'
    else:
        tails = ', '.join('[' + ', '.join({-1: '.below', 0: '.on', 1: '.above'}[s]
                                         for s in row['signs'][1:]) + ']' for row in rows)
        table = f"""def tail (i : Fin signs.length) : List Side :=
  ([{tails}] : List (List Side)).getD i.val []
def rowData (i : Fin signs.length) : List Side := signs.get i :: tail i
theorem diagram_rows :
    diagram.rows = (List.finRange signs.length).map (fun i => (shape i, rowData i)) := rfl
"""
        base_constructor = "Base.ofDiagramWithCuts diagram signs tail shape shape_injective diagram_rows"
        layout_name, locus_name, theorem_name = 'quotientArtifact', 'quotientLocus', 'quotientCertified'
    return source + f"""
open CertifiedTopology.PowerGraph TopologyArtifact

namespace CertifiedIntersection

open CertifiedDiagram

{system_def(equations, coords, 'PowerGraph.Space')}

noncomputable def q : PowerGraph.Equation := ⟨{gpoly}, {cpoly}, p0, {str(reduction.power == 4).lower()}⟩

def signs : List Side := [{sign_literal}]
{base_row_source(rows)}
{table}
noncomputable def base : Base q :=
  {base_constructor} shape_nonempty incident incident_correct

def {layout_name} := Base.compute signs incident

def {locus_name} : Set PowerGraph.Space := {{p | input0 p = 0 ∧ input1 p = 0}}

noncomputable def eliminated (p : PowerGraph.Space) : ℝ := input{i} p - {rat(reduction.multiple)} * input{1-i} p

private theorem normalized_graph (t w h : ℝ) :
    eliminated ((t,w),h) = {rat(a)} * (w - Plane.value q.graph (t,h)) := by
  norm_num [eliminated, input0, input1, q, Plane.value, Plane.specialize] <;> ring

private theorem normalized_height (t h : ℝ) :
    input{1-i} {substituted} = {normalized} := by
  norm_num [input{1-i}, q, p0, Equation.power, Plane.value, Plane.specialize] <;> ring

theorem {theorem_name} : Valid {layout_name} base.carrier {locus_name} := by
  have eq : q.locus = {locus_name} := by
    ext p
    obtain ⟨⟨t,w⟩,h⟩ := p
    change (w = Plane.value q.graph (t,h) ∧ q.power (h - q.center.eval t) = q.radicand.eval t) ↔
      input0 ((t,w),h) = 0 ∧ input1 ((t,w),h) = 0
    have system : (eliminated ((t,w),h) = 0 ∧ input{1-i} ((t,w),h) = 0) ↔
        input0 ((t,w),h) = 0 ∧ input1 ((t,w),h) = 0 := by
      unfold eliminated
      constructor <;> rintro ⟨h₀,h₁⟩ <;> constructor <;> linarith
    apply Iff.trans _ system
    have hg : eliminated ((t,w),h) = 0 ↔ w = Plane.value q.graph (t,h) := by
      rw [normalized_graph, mul_eq_zero]
      norm_num
      exact sub_eq_zero
    rw [hg]
    apply and_congr_right
    intro hy
    subst w
    rw [normalized_height]
    symm
    {height_equiv}
  rw [← eq]
  exact base.solve_correct

end CertifiedIntersection

""" + (f"""def main : IO Unit := do
  let result := CertifiedIntersection.artifact.toJson fun (i, upper) =>
    Lean.Json.mkObj [("base_row", Lean.toJson i.val), ("upper", Lean.toJson upper),
      ("dimension", Lean.toJson (if i.val % 2 = 0 then (1 : Nat) else 0))]
  IO.println result.compress
""" if tests is None else ""), rows


@dataclass
class SquarePullbackPlan:
    equations: list
    mask: tuple
    graph: GraphReduction
    tests: list
    probes: list
    witnesses: list


def add_polynomials(a, b):
    return poly(x + y for x, y in itertools.zip_longest(a, b, fillvalue=0))


def radical_trace(coefficients, center, radicand):
    """Reduce a polynomial in height about its center modulo w² - radicand."""
    powers = [(Fraction(1),)]
    for _ in range(len(coefficients) - 1):
        powers.append(mul(powers[-1], center))
    shifted = [()] * len(coefficients)
    for k, coefficients_at_height in enumerate(coefficients):
        for j in range(k + 1):
            term = mul(coefficients_at_height, powers[k - j])
            shifted[j] = add_polynomials(shifted[j], poly(math.comb(k, j) * v for v in term))
    witness = [()] * max(0, len(shifted) - 2)
    for j in range(len(shifted) - 1, 1, -1):
        witness[j - 2] = shifted[j]
        shifted[j - 2] = add_polynomials(shifted[j - 2], mul(shifted[j], radicand))
    a, b = (shifted + [(), ()])[:2]
    return a, b, witness


def square_pullback_plans(equations):
    """Compose any applicable coordinate-square reduction with a radial graph."""
    even_axes = [k for k in range(3)
                 if any(p[k] for eq in equations for p in eq)
                 and all(p[k] % 2 == 0 for eq in equations for p in eq)]
    for count in range(len(even_axes), 0, -1):
        for selected in itertools.combinations(even_axes, count):
            mask = tuple(k in selected for k in range(3))
            quotient = [{tuple(e // 2 if mask[k] else e for k, e in enumerate(p)): c
                         for p, c in eq.items()} for eq in equations]
            for g in graph_reductions(quotient):
                if g.power > 2:
                    continue
                tests = [g.radicand]
                probes, witnesses = [], []
                for coefficients in [[poly([0, 1])], g.graph, [(), poly([1])]]:
                    a, b, witness = radical_trace(coefficients, g.center, g.radicand)
                    difference = add_polynomials(mul(a, a), poly(-v for v in mul(mul(b, b), g.radicand)))
                    indices = []
                    for test in (a, b, difference):
                        if test not in tests:
                            tests.append(test)
                        indices.append(tests.index(test))
                    probes.append(tuple(indices))
                    witnesses.append(witness)
                yield SquarePullbackPlan(quotient, tuple(mask[k] for k in g.axes),
                                         g, tests, probes, witnesses)


def square_pullback_source(equations, plan):
    source, rows = graph_source(plan.equations, plan.graph, plan.tests)
    source = source.replace('import CertifiedTopology.IntersectionIO',
                            'import CertifiedTopology.IntersectionIO\n'
                            'import CertifiedTopology.SquarePullback\nimport CertifiedTopology.RadicalSign')
    boolean_mask = ', '.join(str(value).lower() for value in plan.mask)
    coords = [''] * 3
    for k, coordinate in zip(plan.graph.axes, ['p.1.1', 'p.1.2', 'p.2'], strict=True):
        coords[k] = coordinate
    originals = system_def(equations, coords, 'PowerGraph.Space').replace('def input', 'def original')
    x, y, z = [f'{v}^2' if squared else v for v, squared in zip('xyz', plan.mask, strict=True)]
    probes = ', '.join(f'({a}, {b}, {c})' for a, b, c in plan.probes)
    square_identity = 'hw' if any(map(any, plan.witnesses)) else '_hw'
    trace_proofs = []
    for k, witness in enumerate(plan.witnesses):
        a, b, _ = plan.probes[k]
        lhs = ['t', 'Plane.value q.graph (t, q.center.eval t + w)', 'q.center.eval t + w'][k]
        trace_proofs.append(f'  · change {lhs} = p{a}.eval t + p{b}.eval t * w')
        normalize = f'norm_num [q, p0, p{a}, p{b}, Plane.value, Plane.specialize]'
        trace_proofs.append(f'    {normalize}' if any(witness) else f'    {normalize} <;> ring')
        if any(witness):
            expr = ' + '.join(f'({expression(c, "t")}) * w^{j}' for j, c in enumerate(witness) if c)
            trace_proofs.append('    simp [p0] at hw')
            trace_proofs.append(f'    linear_combination ({expr}) * hw')
    difference_proofs = []
    for a, b, c in plan.probes:
        difference_proofs.append(
            f'  · change p{c}.eval t = (p{a}.eval t)^2 - (p{b}.eval t)^2 * p0.eval t\n'
            f'    norm_num [p{a}, p{b}, p{c}, p0] <;> ring')

    return source + f"""
namespace CertifiedIntersection
open CertifiedDiagram PowerGraph TopologyArtifact

{originals}

def mask : SquarePullback.Signs := ![{boolean_mask}]
def probes : Fin 3 → Nat × Nat × Nat := ![{probes}]

def label (i : Fin quotientArtifact.cells.length) (k : Fin 3) : Side :=
  let cell := quotientArtifact.cells.get i
  let (a,b,c) := probes k
  let values := rowData cell.1
  RadicalSign.classify cell.2 (signs.get cell.1)
    (values[a]?.getD .on) (values[b]?.getD .on) (values[c]?.getD .on)

private theorem probe_sign (i : Fin signs.length) (t : ℝ) (ht : t ∈ Plane.strip (shape i)) (j : Nat) :
    side ((inputs[j]?.getD 0).eval t) 0 = ((rowData i)[j]?.getD .on) := by
  have h := diagram.valid (shape i, rowData i) (by
    rw [diagram_rows]
    exact List.mem_map_of_mem (List.mem_finRange i)) t ht
  have hs := congrArg (fun xs : List Side => xs[j]?.getD .on) h
  simp only [List.getElem?_map] at hs
  cases he : inputs[j]? <;> simpa [he] using hs

private theorem trace_identity (k : Fin 3) (t w : ℝ) ({square_identity} : w^2 = p0.eval t) :
    SquarePullback.coords ((t, Plane.value q.graph (t, q.center.eval t + w)), q.center.eval t + w) k =
      (inputs[(probes k).1]?.getD 0).eval t + (inputs[(probes k).2.1]?.getD 0).eval t * w := by
  fin_cases k
{chr(10).join(trace_proofs)}

private theorem trace_difference (k : Fin 3) (t : ℝ) :
    (inputs[(probes k).2.2]?.getD 0).eval t =
      ((inputs[(probes k).1]?.getD 0).eval t)^2 -
        ((inputs[(probes k).2.1]?.getD 0).eval t)^2 * p0.eval t := by
  fin_cases k
{chr(10).join(difference_proofs)}

private theorem label_correct (i : Fin quotientArtifact.cells.length) (p : PowerGraph.Space)
    (hp : p ∈ base.carrier (quotientArtifact.cells.get i)) (k : Fin 3) :
    side (SquarePullback.coords p k) 0 = label i k := by
  let c := quotientArtifact.cells.get i
  obtain ⟨t, ht, rfl⟩ := hp
  have rad : side (p0.eval t) 0 = signs.get c.1 := base.sign_correct c.1 t ht
  have hbranch := (base.mem_solve c).mp (List.get_mem _ i)
  have hd : 0 ≤ p0.eval t := by
    by_contra! h
    have hn : side (p0.eval t) 0 = .below := by simp [side, h]
    change c.2 ∈ branches (signs.get c.1) at hbranch
    rw [← rad, hn] at hbranch
    exact List.not_mem_nil hbranch
  let w := if c.2 then √(p0.eval t) else -√(p0.eval t)
  have hw : w^2 = p0.eval t := by
    unfold w
    cases c.2 <;> simp [Real.sq_sqrt hd]
  rw [show path q c.2 t = ((t, Plane.value q.graph (t, q.center.eval t + w)), q.center.eval t + w) from rfl,
      trace_identity k t w hw]
  unfold w
  rw [RadicalSign.classify_correct c.2 hd, ← trace_difference k t]
  change _ = RadicalSign.classify c.2 (signs.get c.1)
    (((rowData c.1)[(probes k).1]?).getD .on) (((rowData c.1)[(probes k).2.1]?).getD .on)
    (((rowData c.1)[(probes k).2.2]?).getD .on)
  rw [rad, probe_sign _ _ ht, probe_sign _ _ ht, probe_sign _ _ ht]

def artifact := SquarePullback.layout quotientArtifact mask label
noncomputable def carrier := SquarePullback.carrier quotientArtifact mask base.carrier
def locus : Set PowerGraph.Space := {{p | original0 p = 0 ∧ original1 p = 0}}

private theorem original_zero (p : PowerGraph.Space) :
    SquarePullback.quotient mask p ∈ quotientLocus ↔ p ∈ locus := by
  obtain ⟨⟨x,y⟩,z⟩ := p
  rw [show SquarePullback.quotient mask ((x,y),z) = (({x},{y}),{z}) from rfl]
  change (input0 _ = 0 ∧ input1 _ = 0) ↔ original0 _ = 0 ∧ original1 _ = 0
  have h₀ : input0 (({x},{y}),{z}) = original0 ((x,y),z) := by
    simp only [input0, original0] <;> ring
  have h₁ : input1 (({x},{y}),{z}) = original1 ((x,y),z) := by
    simp only [input1, original1] <;> ring
  rw [h₀, h₁]

theorem certified : Valid artifact carrier locus := by
  have eq : SquarePullback.quotient mask ⁻¹' quotientLocus = locus := Set.ext original_zero
  rw [← eq]
  exact SquarePullback.certified quotientCertified mask label label_correct

theorem certifiedStratumClosure (i : Fin artifact.cells.length) :
    closure (carrier (artifact.cells.get i)) =
      ⋃ j : {{j // artifact.incident i j = true}}, carrier (artifact.cells.get j.val) :=
  certified.closure_eq i

end CertifiedIntersection

open CertifiedIntersection in
def main : IO Unit := do
  let report := artifact.toJson fun (i,s) =>
    let (row,upper) := quotientArtifact.cells.get i
    Lean.Json.mkObj [
      ("dimension", Lean.toJson (if row.val % 2 = 0 then 1 else 0 : Nat)),
      ("base_row", Lean.toJson row.val),
      ("upper", Lean.toJson upper),
      ("signs", Lean.toJson ((List.finRange 3).map fun k =>
        (if mask k then some (if label i k == .on then 0 else if s k then 1 else -1) else none : Option Int)))]
  IO.println report.compress
""", rows


@dataclass
class SquareReduction:
    axes: tuple
    matrix: tuple
    determinant: tuple
    numerators: tuple
    orientation: int


def minor(a, b, c, d):
    return poly(x-y for x, y in itertools.zip_longest(mul(a, d), mul(b, c), fillvalue=0))


def square_reductions(equations):
    """Solve two linear equations in the squared fiber coordinates by Cramer's rule."""
    for x in range(3):
        y, z = (k for k in range(3) if k != x)
        if any((p[y], p[z]) not in {(0, 0), (2, 0), (0, 2)} for f in equations for p in f):
            continue

        def column(f, powers):
            terms = {p[x]: c for p, c in f.items() if (p[y], p[z]) == powers}
            return poly(terms.get(i, 0) for i in range(max(terms, default=-1)+1))

        (a, b, c), (d, e, f) = [
            [column(eq, k) for k in [(2, 0), (0, 2), (0, 0)]] for eq in equations]
        det = minor(a, b, d, e)
        if not det or not det[0]:
            continue
        orientation = 1 if det[0] > 0 else -1

        def orient(p):
            return poly(orientation*v for v in p)

        det = orient(det)
        # A positive constant plus nonnegative even powers is everywhere invertible.
        if any(v < 0 or (i % 2 and v) for i, v in enumerate(det)):
            continue
        yield SquareReduction((x, y, z), (a, b, d, e), det,
                               (orient(minor(b, c, e, f)), orient(minor(c, a, f, d))),
                               orientation)


def square_source(equations, r):
    source, rows = generate(r.numerators)
    source = source.replace('import CertifiedTopology.Isolation',
                            'import CertifiedTopology.SquareFibers\nimport CertifiedTopology.IntersectionIO\n'
                            + GENERATED_OPTIONS)
    sides = {-1: '.below', 0: '.on', 1: '.above'}
    labels = ', '.join(f'({sides[u]}, {sides[v]})' for u, v in (row['signs'] for row in rows))
    coords = ['']*3
    for k, field in zip(r.axes, ['p.1', 'p.2.1', 'p.2.2']):
        coords[k] = field
    a, b, d, e = [f'({expression(poly(r.orientation*v for v in p), "x")})' for p in r.matrix]
    return source + f"""
namespace CertifiedIntersection

open CertifiedDiagram TopologyArtifact SquareFibers

{system_def(equations, coords, 'SquareFibers.Space')}

def signs : List (Side × Side) := [{labels}]
{base_row_source(rows)}
noncomputable def denom : Polynomial ℝ := {polynomial(r.determinant)}

private theorem positive (x : ℝ) : 0 < denom.eval x := by
  norm_num [denom] <;> positivity

noncomputable def base := SquareFibers.ofDiagram (P := p0) (Q := p1) positive diagram
  shape signs.get incident shape_injective rfl shape_nonempty incident_correct

def artifact := SquareFibers.layout signs.get incident

def locus : Set SquareFibers.Space := {{p | input0 p = 0 ∧ input1 p = 0}}

theorem certified : Valid artifact (SquareFibers.carrier base) locus := by
  have eq : locus = SquareFibers.locus base := by
    ext ⟨x,y,z⟩
    change (input0 (x,y,z) = 0 ∧ input1 (x,y,z) = 0) ↔
      y^2 = p0.eval x / denom.eval x ∧ z^2 = p1.eval x / denom.eval x
    have hd := (positive x).ne'
    rw [eq_div_iff hd, eq_div_iff hd]
    constructor
    · rintro ⟨h,k⟩
      simp only [input0,input1,p0,p1,denom,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_zero] at h k ⊢
      constructor
      · linear_combination {e} * h - {b} * k
      · linear_combination {a} * k - {d} * h
    · rintro ⟨h,k⟩
      constructor
      · apply (mul_eq_zero.mp ?_).resolve_left hd
        simp only [input0,p0,p1,denom,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_zero] at h k ⊢
        linear_combination {r.orientation} * ({a} * h + {b} * k)
      · apply (mul_eq_zero.mp ?_).resolve_left hd
        simp only [input1,p0,p1,denom,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_zero] at h k ⊢
        linear_combination {r.orientation} * ({d} * h + {e} * k)
  rw [eq]
  exact SquareFibers.certified base

theorem certifiedStratumClosure (i : Fin artifact.cells.length) :
    closure (SquareFibers.carrier base (artifact.cells.get i)) =
      ⋃ j : {{j // artifact.incident i j = true}}, SquareFibers.carrier base (artifact.cells.get j.val) :=
  certified.closure_eq i

end CertifiedIntersection

def main : IO Unit := do
  let result := CertifiedIntersection.artifact.toJson fun (i,u,v) =>
    Lean.Json.mkObj [("base_row", Lean.toJson i.val), ("upper", Lean.toJson [u,v]),
      ("dimension", Lean.toJson (if i.val % 2 = 0 then (1 : Nat) else 0))]
  IO.println result.compress
""", rows


def read_algebraic(rows, roots):
    if not isinstance(rows, list):
        raise ValueError('each equation must be a list of sparse terms')
    terms = []
    for row in rows:
        if not isinstance(row, list) or len(row) != 4:
            raise ValueError('expected four entries per term')
        powers = tuple(row[:3])
        if any(type(p) is not int or p < 0 for p in powers) or sum(powers) > 4:
            raise ValueError('exponents must be nonnegative and have total degree at most four')
        c = row[3]
        if not isinstance(c, dict):
            if type(c) not in (int, str, Fraction):
                raise ValueError('expected a rational or algebraic coefficient')
            c = Fraction(c)
            if c:
                terms.append((powers, c, False))
            continue
        if set(c) != {'polynomial', 'root'} or not isinstance(c['polynomial'], list):
            raise ValueError('an algebraic coefficient needs a polynomial and a root index')
        values = c['polynomial']
        k = c['root']
        if type(k) is not int or k < 0 or any(type(a) not in (int, str, Fraction) for a in values):
            raise ValueError('a root index must be nonnegative and the polynomial must have rational coefficients')
        spec = (poly(values), k)
        if len(spec[0]) < 2:
            raise ValueError('a defining polynomial for an algebraic coefficient must have positive degree')
        if spec not in roots:
            roots.append(spec)
        terms.append((powers, roots.index(spec), True))
    return terms


def computed_definitions(equations, roots):
    def equation(terms):
        return '[' + ', '.join(
            f'⟨{x}, {y}, {z}, ' + (f'.inr ⟨{c}, by decide⟩' if algebraic else f'.inl {rat(c)}') + '⟩'
            for (x, y, z), c, algebraic in terms
        ) + ']'

    specs = ', '.join(f'⟨[{", ".join(map(rat, ps))}], {i}⟩' for ps, i in roots)
    definitions = (f'abbrev rootSpecs : List RootSpec := [{specs}]\n'
                   f'def input0 : List (SparseTerm rootSpecs.length) := {equation(equations[0])}\n'
                   f'def input1 : List (SparseTerm rootSpecs.length) := {equation(equations[1])}\n')
    return definitions


def computed_source(equations, roots, refine=False):
    definitions = computed_definitions(equations, roots)
    if roots:
        run = """def main : IO Unit :=
  match selectedCoefficients with
  | none => throw (IO.userError "a defining polynomial has no real root at the requested index")
  | some coeffs => IO.println ((artifact coeffs).toJson none).compress
"""
    else:
        run = """def main : IO Unit := IO.println (rationalJson input0 input1).compress
"""
    if refine and roots:
        run = """def main : IO Unit :=
  match selectedCoefficients with
  | none => throw (IO.userError "a defining polynomial has no real root at the requested index")
  | some coeffs =>
    let a := artifact coeffs
    IO.println (a.topologyJson none).compress
"""
    elif refine:
        run = """def main : IO Unit :=
  let a := artifact (.origin RealModel.rational)
  IO.println (a.topologyJson (some fun c => Lean.toJson (toString (show ℚ from c)))).compress
"""
    solution = """def selectedCoefficients := coefficients rootSpecs

theorem certifiedCoefficients (coeffs : ExactPoint RealModel.rational rootSpecs.length)
    (h : selectedCoefficients = some coeffs) (i : Fin rootSpecs.length) :
    (rootSpecs.get i).realValue = some (coeffs.value i.rev) :=
  coefficients_correct h i

def artifact (coeffs : ExactPoint RealModel.rational rootSpecs.length) :=
  ComputedInput.solve coeffs input0 input1

def refinement (coeffs : ExactPoint RealModel.rational rootSpecs.length) :=
  ComputedInput.solveStrata coeffs input0 input1

noncomputable def inputLocus : Set (Fin 3 → ℝ) :=
  {x | (input0.map (fun t => t.evalSpec rootSpecs x)).sum = 0 ∧
       (input1.map (fun t => t.evalSpec rootSpecs x)).sum = 0}

theorem certifiedLocus (coeffs : ExactPoint RealModel.rational rootSpecs.length)
    (h : selectedCoefficients = some coeffs) :
    ComputedTopology.locus coeffs.model (sparse coeffs input0) (sparse coeffs input1) = inputLocus := by
  ext x
  simp only [ComputedTopology.locus, inputLocus, Set.mem_ofPred_eq, sparse_correct, SparseTerm.eval_spec h]

theorem certified (coeffs : ExactPoint RealModel.rational rootSpecs.length)
    (h : selectedCoefficients = some coeffs) (x : Fin 3 → ℝ) :
    x ∈ inputLocus ↔
      ∃! c, c ∈ (artifact coeffs).cells ∧ x ∈ c.carrier := by
  rw [← certifiedLocus coeffs h]
  exact (artifact coeffs).partition x

theorem certifiedComponents (coeffs : ExactPoint RealModel.rational rootSpecs.length)
    (h : selectedCoefficients = some coeffs)
    (i : Fin (artifact coeffs).cells.length) {x : Fin 3 → ℝ}
    (hx : x ∈ ComputedTopology.carrier (artifact coeffs).cells i) :
    connectedComponentIn inputLocus x =
      ⋃ j : {j // (artifact coeffs).labels.get i = (artifact coeffs).labels.get j},
        ComputedTopology.carrier (artifact coeffs).cells j.val := by
  rw [← certifiedLocus coeffs h]
  exact (artifact coeffs).component_correct i hx

theorem certifiedStrata (coeffs : ExactPoint RealModel.rational rootSpecs.length)
    (h : selectedCoefficients = some coeffs) (x : Fin 3 → ℝ) :
    x ∈ inputLocus ↔
      ∃! s, s ∈ (refinement coeffs).strata ∧ x ∈ s.carrier := by
  rw [← certifiedLocus coeffs h]
  exact ComputedTopology.stratifyIntersection_correct coeffs.model
    (sparse coeffs input0) (sparse coeffs input1) x

theorem certifiedStratumClosure (coeffs : ExactPoint RealModel.rational rootSpecs.length)
    (i : Fin (refinement coeffs).strata.length) :
    closure ((refinement coeffs).strata.get i).carrier =
      ⋃ j : {j // (refinement coeffs).incidence i j = true},
        ((refinement coeffs).strata.get j.val).carrier :=
  (refinement coeffs).closure_eq (by
    rw [ComputedTopology.zeroSetFormula_correct]
    exact ComputedTopology.locus_closed _ _ _) i

""" + run
    return f"""import CertifiedTopology.ComputedInput

open CertifiedTopology CertifiedTopology.ComputedInput
open CertifiedTopology.ExecutableIsolation CertifiedTopology.CylindricalData

{definitions}
{solution}"""


@dataclass(frozen=True)
class Plan:
    route: str
    steps: tuple
    estimate: int | None
    targets: tuple
    render: Callable[[], tuple[str, dict]]


def projection_work(polynomials, branches):
    """Score a univariate plan by root, coefficient and lift work proxies."""
    squarefree_union = (Fraction(1),)
    coefficient_bits = 0
    for f in dict.fromkeys(polynomials):
        if len(f) <= 1 or definite_quadratic(f):
            continue
        g = exact(f, gcd(f, derivative(f)))
        g = poly(c / g[-1] for c in g)
        squarefree_union = mul(squarefree_union, exact(g, gcd(squarefree_union, g)))
        coefficient_bits += sum(c.numerator.bit_length() + c.denominator.bit_length() for c in f)
    degree = len(squarefree_union) - 1
    # A real line cut at degree distinct roots has at most 2*degree + 1 rows.
    # For each prospective branch charge one row and its endpoint checks.
    return (2 * degree + 1) * (branches + degree) + coefficient_bits


def graph_report(reduction, rows):
    return {'axes': reduction.axes, 'base': rows, 'power': max(2, reduction.power),
            'graph': [list(map(str, c)) for c in reduction.graph],
            'center': list(map(str, reduction.center)),
            'radicand': list(map(str, reduction.radicand))}


def render_graph(equations, reduction):
    source, rows = graph_source(equations, reduction)
    return source, graph_report(reduction, rows)


def render_square_pullback(equations, reduction):
    source, rows = square_pullback_source(equations, reduction)
    report = graph_report(reduction.graph, rows)
    report['squared_axes'] = [k for k, squared in zip(reduction.graph.axes, reduction.mask) if squared]
    report['sign_probes'] = reduction.probes
    report['projection_polynomials'] = [list(map(str, p)) for p in reduction.tests]
    return source, report


def render_square_fibers(equations, reduction):
    source, rows = square_source(equations, reduction)
    return source, {'axes': reduction.axes, 'base': rows,
                    'numerators': [list(map(str, p)) for p in reduction.numerators],
                    'denominator': list(map(str, reduction.determinant))}


def render_affine(equations, factors):
    return affine_source(equations, factors), {}


def render_cad(terms, roots, stratify):
    return computed_source(terms, roots, stratify), {}


def intersection_plans(equations, terms, roots, stratify):
    """Enumerate reductions whose algebraic preconditions can be tested cheaply."""
    if equations is not None:
        io = 'CertifiedTopology.IntersectionIO'
        factors = [affine_factors(f) for f in equations]
        if all(f is not None for f in factors):
            yield Plan('affine', ('affine factors', 'rational cells'),
                       (1 + sum(map(len, factors))) ** 2, (io,),
                       partial(render_affine, equations, factors))
        for g in graph_reductions(equations):
            yield Plan('power_graph', ('linear elimination', 'univariate graph'),
                       projection_work([g.radicand], 1 if g.power == 1 else 2),
                       ('CertifiedTopology.PowerGraph', io), partial(render_graph, equations, g))
        for s in square_reductions(equations):
            yield Plan('square_fibers', ('linear solve in squared fibers', 'univariate signs'),
                       projection_work(s.numerators, 4),
                       ('CertifiedTopology.SquareFibers', io), partial(render_square_fibers, equations, s))
        for s in square_pullback_plans(equations):
            branches = (1 if s.graph.power == 1 else 2) * 2 ** sum(s.mask)
            yield Plan('square_pullback', ('detect even exponents', 'coordinate-square quotient',
                                          'linear elimination', 'univariate radical signs',
                                          'glue at coordinate zeros'),
                       projection_work(s.tests, branches),
                       ('CertifiedTopology.SquarePullback', 'CertifiedTopology.RadicalSign', io),
                       partial(render_square_pullback, equations, s))
    yield Plan('cad', ('cylindrical algebraic decomposition',), None,
               ('CertifiedTopology.ComputedInput',),
               partial(render_cad, terms, roots, stratify))


def execute_plan(plan, path):
    source, details = plan.render()
    path.write_text(source)
    options = {'cwd': ROOT, 'stdout': subprocess.PIPE, 'stderr': subprocess.STDOUT,
               'text': True, 'check': True}
    subprocess.run(['lake', 'build', *plan.targets], **options)
    lean = subprocess.run(['lake', 'env', 'lean', '--run', str(path)], **options)
    return source, details, json.loads(lean.stdout.splitlines()[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, help='JSON array containing the two sparse equations')
    parser.add_argument('--lean', type=Path, help='save the checked Lean artifact')
    parser.add_argument('--stratify', action='store_true',
                        help='include the frontier stratification and exact closure table')
    parser.add_argument('--explain-plan', action='store_true',
                        help='include the selected reductions and the estimates used for ranking')
    args = parser.parse_args()
    try:
        raw = json.loads(args.input.read_text(), parse_float=Fraction)
        if not isinstance(raw, list) or len(raw) != 2:
            raise ValueError('expected exactly two equations')
        roots = []
        terms = [read_algebraic(f, roots) for f in raw]
        equations = None if roots else [read_equation(f) for f in raw]
    except (ValueError, OSError, ZeroDivisionError) as error:
        parser.error(str(error))
    plans = sorted(intersection_plans(equations, terms, roots, args.stratify),
                   key=lambda plan: (plan.estimate is None, plan.estimate or 0))
    rejected = []
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'Intersection.lean'
        for selected in plans:
            try:
                source, details, output = execute_plan(selected, path)
                break
            except subprocess.CalledProcessError as error:
                if selected.route == 'cad':
                    sys.stderr.write(error.stdout)
                    raise SystemExit(error.returncode) from error
                rejected.append(selected.route)
                sys.stderr.write(f'{selected.route} did not produce a checked result\n{error.stdout}')
    if args.lean:
        args.lean.write_text(source)
    report = {'route': selected.route, **details}
    if args.explain_plan:
        report['plan'] = {'steps': selected.steps, 'estimate': selected.estimate,
                          'candidates': len(plans), 'rejected': rejected}
    if args.stratify and selected.route == 'cad':
        report.update(output)
    else:
        report['cells'] = output
        if args.stratify:
            report['strata'] = [{'dimension': row['cell']['dimension'], 'closure': row['closure']}
                                for row in output]
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
