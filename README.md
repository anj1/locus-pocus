# Certified topology of algebraic families

This Lean 4 project computes sign-invariant cylindrical algebraic decompositions over real algebraic coefficients. It also certifies how the topology of a quadratic zero fiber varies with a polynomial parameter. Parameter coordinates come first in cylindrical order. Topological statements use the usual Euclidean topology.

| Input | Computation | Lean guarantee |
| --- | --- | --- |
| Boolean combinations of signs of products of affine forms, in any dimension | Exact projection and lifting over an ordered field. Executable over the rationals. | Every point belongs to a unique cell, each cell contains its sample, and all factor signs are constant there. The selected cells describe the formula exactly. Every real output cell is convex and contractible. |
| Univariate polynomials over an executable ordered field embedded in ℝ | Squarefree reduction and adaptive dyadic isolation in Lean | The algorithm terminates and isolates every distinct real root in order. Zero polynomials and roots on subdivision endpoints are handled explicitly. |
| One equation `a(x)y² + b(x)y + c(x) = 0`, with rational polynomial coefficients of any degree in `x` | Project the three coefficients and their discriminant, then classify each base cell | A fiber-preserving homeomorphism of the cylinder identifies the family on each cell with a fixed model. The model is empty, a point, two points, or the whole line. |
| Finite lists of real bivariate polynomials | Squarefree projection, univariate root isolation over ℝ, and continuous root lifting. | Every point lies in exactly one cell, all input signs are constant on each cell, and the cells project cylindrically. Each cell is homeomorphic to a product of two real intervals or points. |
| Two real quadric equations in three variables | Exact vertical fiber decisions with specialized planar fast paths and the general planar CAD as a fallback. | The cells partition the intersection. Each has a sample and is contractible. Certified closure incidences determine the connected components of the whole intersection. |
| Two polynomial equations with real algebraic coefficients of total degree at most four in three variables | Exact root isolation over finite algebraic extensions, fraction-free projection, lifting from exact samples, and frontier refinement. | A cylindrical partition with Euclidean cell models, exact connected components, and a finite locally closed stratification with a certified closure table. |
| Univariate formulas with arbitrary real coefficients | Lean's mathematical root multiset and a one-dimensional CAD | A total, noncomputable specification with an exact solution-set theorem. |

The executable solver is in `CertifiedTopology.ComputedInput`. Earlier mathematical constructions over arbitrary real coefficients and their certificate interfaces remain available.

### Common topological specification

`TopologicalSpecification X` presents every route as a finite indexed family of
subsets of `X`. `TopologicalSpecification.Valid` gives the shared guarantee:
the pieces are nonempty and locally closed, cover the input locus, and are
pairwise disjoint (with uniqueness expressed at the level of indices). Its
`partition` theorem packages coverage and uniqueness as `∃! i, x ∈ carrier i`.
The original cell and stratum types remain available; the adapters only change
the public view.

Additional guarantees are explicit rather than falsely imposed on every route:

| Route | Common adapters | Additional certified capabilities |
| --- | --- | --- |
| Specialized `TopologyArtifact.Valid` | `toTopologicalValid` | `toFrontierValid` and `toComponentsValid` |
| Raw `ComputedTopology.Intersection` | `toTopologicalValid` | `toComponentsValid` |
| General `CADDecision.Stratification` | `toTopologicalValid` | `toFrontierValid` |

The corresponding data views are `toTopologicalSpecification`,
`toFrontierSpecification`, and `toComponentSpecification`.
`Frontier.Valid.relativeClosure_eq` applies even to an open or locally closed
input; `Frontier.Valid.closure_eq` takes closedness as an explicit hypothesis.
`Components.Valid.component_correct` identifies the labels with the actual
connected components. A raw CAD intersection has no frontier adapter because
its cells need not be frontier-compatible, while a general stratification has
no component adapter because its strata need not be connected.

## Compute an intersection from input

`scripts/intersection.py` takes two sparse polynomial equations in three
variables. A term is `[x exponent, y exponent, z exponent, coefficient]` and its
total degree must be at most four. Coefficients can be integers, finite decimals,
or rational strings. An algebraic coefficient can be written as
`{"polynomial": [-2, 0, 1], "root": 1}`, which denotes the positive root of
`x² − 2`. The polynomial uses ascending powers and the zero-based index counts
distinct real roots in increasing order. An empty equation list denotes the
zero polynomial.

```sh
source ~/lean/env.sh
cat > /tmp/intersection.json <<'EOF'
[
  [[0, 1, 0, 1], [4, 0, 0, -1]],
  [[0, 0, 2, 1], [3, 0, 0, -1], [4, 0, 0, 1]]
]
EOF
python3 scripts/intersection.py /tmp/intersection.json --stratify --lean /tmp/Intersection.lean
lake env lean /tmp/Intersection.lean
```

This input defines a compact cusp on the graph `y = x⁴`. The command derives its
cells, directed closure incidences, and connected components. The report uses
zero-based cell indices. Each `closure` array lists all cells contained in the
closure of its row's cell, including that cell itself. Equal `component` values
identify cells in the same connected component.

The planner enumerates applicable reductions and coordinate choices. It ranks
univariate plans using the degree of the squarefree projection union,
coefficient bit sizes, and the number of potential branches. The score is a
work estimate. Lean checks the selected certificate, and a rejected
specialization leaves the remaining candidates and general CAD available.
Use `--explain-plan` to see the selected steps and estimate.

- The affine route searches for rational affine factors of the expanded
  equations. Lean verifies the factorization identities and computes the CAD,
  samples, closure table, and labels in exact rational arithmetic.
- The polynomial graph route tries coordinate permutations and eliminates one
  variable using a constant linear coefficient. It can expose the linear
  coefficient by subtracting a rational multiple of the other equation. It
  supports a graph in the remaining height or a shifted second or fourth power
  of the height with constant leading coefficient. The report's `axes` gives
  the original coordinate indices in the order parameter, eliminated
  coordinate, height. The `graph` array is indexed by the height exponent.
  Its entries, `center`, and `radicand` use ascending powers of the parameter.
  Each lifted cell references a base row and a branch of the indicated root.
  Lean checks the elimination identities, the real root isolations, and the
  closure tests against the real intervals, then computes the lifted topology.

For the affine and graph routes, Lean proves that every cell is locally closed
and contractible and that every point of the original locus belongs to exactly
one cell. The generated file exports `CertifiedIntersection.artifact`,
`CertifiedIntersection.locus`, and `CertifiedIntersection.certified`.
`TopologyArtifact.Valid.closure_eq` identifies each cell closure with the
reported union. `TopologyArtifact.Valid.component_correct` identifies each
reported component with the connected component in the original real locus.

The `square_fibers` route recognizes rational equations linear in two
squared coordinates over the remaining coordinate. It uses Cramer's rule
when the signed determinant has a positive constant term and all remaining
terms are nonnegative even powers. A checked univariate sign diagram for
the two numerators selects the signed square roots on each base row.
Branches meet at an endpoint exactly when each differing coordinate sign
has zero radicand there. With `--stratify`, the report includes this
directed closure table in `strata`. The `axes` field lists the base axis
followed by the two axes corresponding to the entries of `upper`.

The `square_pullback` route detects coordinates with even exponents throughout
the input, halves those exponents, and tries graph elimination on the quotient.
On a quadratic graph, each quotient coordinate reduces to
`A(t) + B(t) * w`, where `w² = D(t)`. The planner derives the polynomials
`D`, `A`, `B`, and `A² - B²D` that determine the signs of the branches.
Lean checks these identities and their sign table, keeps branches with
nonnegative squared coordinates, and glues signs at their zeros. The
`squared_axes` list gives original coordinate indices. Cell signs are in
the order of `axes`, with `null` for unsquared coordinates. The report also
includes the projection polynomials and the indices used for each coordinate's
sign tests.

```sh
python3 scripts/intersection.py trials/sphere-symmetric-quartic.json \
  --explain-plan --stratify --lean /tmp/SquarePullback.lean
```

The general `cad` route computes directly from the sparse input. Its squarefree
and common-root computations remove common coefficient factors from
pseudo-remainders, checking separately where those factors vanish. When only
one parameter remains, the solver reduces coefficients modulo the polynomial
known to vanish on an exceptional branch. It splits projection tests using
checked product identities, retaining all factors that can vanish.
Lifting isolates the distinct real roots of each nonzero specialized polynomial
and merges shared roots in exact order. Arithmetic at an algebraic sample
uses a polynomial inverse when the numerator is coprime to its defining
polynomial. A nullified polynomial contributes no boundaries to the stack.
The report numbers rows from zero, with sectors at even indices and root
sections at odd indices. Rational reports include the nested ascending coefficients of
each row's root source. The generated Lean artifact retains the exact cell
codes for algebraic inputs as well. Its `inputLocus` interprets coefficients
using the specified root indices. `certifiedCoefficients` checks those indices,
and `certified` identifies the computed cell partition with `inputLocus`.

Computing closure overlaps and frontier refinements can take substantially
longer than projection and lifting. On the CAD route, `closure_overlap` lists
the other cells whose ambient closures intersect the row's closure.
`ComputedTopology.Intersection.closure_correct`
certifies a first-order formula for each entire closure, and
`ComputedTopology.Intersection.component_correct` identifies each label with
the actual connected component.

Use `--stratify` to compute a frontier-compatible refinement of the
cylindrical partition. Its `strata` array gives each stratum's dimension and
the indices of the strata making up its closure. Lean proves that these sets
partition the input locus and that each stratum is locally closed and
homeomorphic to an open subset of the reported Euclidean dimension.
On the CAD route, the generated Lean artifact exports `certifiedStrata` and
`certifiedStratumClosure` and retains each stratum's exact formula.
The affine, power-graph, square-fiber, and square-pullback routes already
produce cells satisfying the frontier condition.

Refinement computes the boundaries of the CAD cells and recurses on a
residual of strictly smaller dimension. At each stage it respects the
closures of all earlier strata. Closure decisions and general refinement
can dominate runtime, especially for curved cells that require quantified
CAD.

`CADDecision.stratify` accepts a Boolean or quantified semialgebraic formula
over the same exact coefficient fields. Its `relativeClosure_eq` theorem
describes which strata make up the closure inside the input set, including
when the input set is open or locally closed.

The first refinement layer reuses the solved intersection as a
`Classification`. Layer assembly retains certified negative incidence
entries, so report generation skips containment for distinct pieces in the
same upper layer and for the excluded direction between layers.

`BoundaryLabels.Partition` records a target, a batch of source indices,
nonempty pieces, constant closure labels, and original-cell ownership.
`commonWitness` certifies simultaneous intersections; `globally_disjoint`
requires coverage of every possible meeting before turning absence into
global disjointness. The geometric producer classifies all supported
quantifier-free descriptions together and reads labels from exact samples.
Unsupported sources remain explicit: only uncovered pairs reach the existing
box/prefix tests and quantified solver. No Python polynomial recognizers
were added.

Components use linear-size stars for realized label sets, with residual
joins for uncovered pairs. The existing verified merge routine processes
these joins in the previous report's row order, preserving its numeric
component representatives. This reduces the number of joins, but is not a verified
near-linear union-find implementation. Public `closure_overlap` rows still
expand the symmetric cliques.

Default intersection refinement now consumes the shared boundary batch.
`Partition.wall_correct` identifies its cuts with the entire original cell
boundary wall. `cutLayerFromWall` then certifies new-piece compatibility and
strict dimension decrease using the existing recursion. A structural formula
cost chooses between equivalent trace-piece and original boundary formulas,
avoiding an expanded root source when it would make the representation
larger. This estimate does not guarantee minimum runtime. Earlier closure
constraints continue into the residual. General open/locally closed formulas
retain the existing relative-closure recursion.

`StraightLiftCertificate` now produces and checks one certificate for all
sections and sectors of a stack over a positive straight base germ at zero.
`CandidateFences` isolates the nonzero normalized endpoint polynomial;
`StraightStackLimits` assigns every section rank a finite candidate or an
infinite limit. `StackTraceGeometry` proves the resulting section and sector
closure formulas, including sectors whose endpoints coalesce.
`StraightBoundaryLabels.liftedPartition` checks their labels on the entire
endpoint fiber for the original lifted cell codes. A zero-incoming candidate
is retained for completeness without creating spurious section labels.
`CADUnionRootCount` and `GermRootCount.countsLifted` reuse the source
projection already certified by lifting. Refinement of the counting base
preserves the original stack's ordered root union.

The general CAD intersection solver selects straight traces automatically for
moving planar rows. On an open base interval it measures positive distance
from each finite endpoint, using the increasing or decreasing direction as
appropriate. All selected rows of the stack share the same fence counts.
At an irrational endpoint, the solver can isolate the candidate heights in
an exact algebraic extension and express their comparisons in the original
coefficient field. This handles a height polynomial that vanishes identically
at the endpoint.

Over the base itself, `closure_over_base` identifies each row's closure with
its closed vertical slice, including the adjacent section boundaries of a
sector. The solver joins that slice to the endpoint traces using the original
base, height polynomial, and row index. Independent upper coordinates extend
the formula by a product with their closed slices. Component and refinement
computations reuse the resulting closure labels. A row without a complete
description keeps its existing closure computation.

The same dispatch now handles stacks above arbitrary algebraic CAD arcs
in the planar base. `CADArcFactory` selects curved sections or vertical
sectors from their existing CAD codes; it adds no Python recognizers.
`AlgebraicArcElimination` computes a fraction-free elimination identity and
checks it exactly. Before elimination it removes components on which the
entire height polynomial vanishes, retaining a proof that the chosen
non-nullified arc is preserved. Normalizing the resulting polynomial in
distance from the endpoint supplies complete finite limit candidates.
Candidates from other branches may remain; simultaneous fence counts on
the selected original branch determine which candidates actually receive
roots. This uses checked elimination rather than Puiseux expansions, and
can increase projection degree and the number of extra candidates.

`CADArcCounts` refines only the arc description and fence tests, reusing the
original source-projection proof. `CADArcRows.row_correct` proves the trace
formula for every section and sector of that same stack, including ramified
branches. The lower and upper endpoint traces are joined to the closed
vertical slice over the base arc. Vertical arcs use `VerticalGerm` and
`VerticalRows`: their fixed coordinate and endpoint are evaluated in exact
algebraic extensions, including nested extensions. Independent upper
coordinates reuse these descriptions through the product closure theorem.
Unsupported higher-dimensional incoming cells retain the quantified route.

`BoundaryLabels.onBoundary` accepts these local trace descriptions without
requiring descriptions of the entire ambient closures. `closureFor_correct`
retains the uncovered region as an explicit quantified residual. Global
absence still requires global coverage; absence on one fiber alone does not
establish disjointness.

`GermSign` and `NestedGermSign` compute certified polynomial and rational
signs for one-sided and nested positive germs, including ε infinitesimal
relative to every positive power of δ. `ShellTrace` proves the four-side
collar identity, adds central-fiber closure separately, and checks angular
row coverage including point rows. `ShellProjection` substitutes the square
sides, projects the angular coordinate with degree/nullification tests,
and normalizes candidate height polynomials. Its completeness theorem
currently covers finite limits of projection roots, not all labeled trace
endpoints.

The remaining residue-probe shell work includes endpoint completeness for
angular sweeps, nested collar probes, and the wedge comparison. The full
five-stage release gate remains open; arc specialization does not replace
the shell producer needed for two-dimensional incoming base cells.

Run the straight-lift regressions and the paired stack benchmark from the
repository root with the project's Lake environment loaded.

```sh
lake build CertifiedTopology.ComputedTopology
lake env lean --run tests/StraightDispatch.lean
python -m unittest discover -s tests -p test_algebraic_arcs.py
python scripts/benchmark_arcs.py --memory --timeout 15 --output arc-stages.jsonl
python scripts/benchmark_straight.py --memory --timeout 15 --output straight-stages.jsonl
```

The [recorded arc-stack comparison](research/algebraic-arc-trials.jsonl)
uses the identical original lift in both routes. All four simultaneous
certificate runs complete, materialize every trace row, and pass the runtime
checker. The quantified route times out in each case with a 15-second
process budget. Excluding lifting and process startup, elimination,
normalization, isolation, production, trace formulas and checking together
take approximately 1.80 s for the cusp, 0.17 s for branch-dependent limits,
0.38 s for escape, and 4.87 s for the composite fixture.

These are local specialization measurements. They exclude global boundary
label classification and frontier refinement. The [cusp frontier diagnostic](research/algebraic-arc-frontier.json)
finishes raw closure labels and components but times out after 180 seconds
while constructing the refinement; directed incidence materialization is
not reached. The existing Lean theorem still proves the directed closure
contract for every result returned by that recursion. This does not establish
an end-to-end frontier scalability improvement.

The general CAD stage benchmark uses the same dependency environment.

```sh
python scripts/benchmark_cad.py --memory --timeout 60 --output cad-stages.jsonl trials/*.json
python scripts/benchmark_cad.py --pairwise --timeout 60 --output cad-pairwise.jsonl trials/*.json
python -m unittest discover -s tests -p test_cad_postprocessing.py
```

Each input runs through forced general CAD and normal dispatch. Forced CAD
reports lifting, boundary-label production, raw overlap, refinement,
incidence-row materialization, and component-label timings. Stage events
are flushed before and after work; timeouts retain the last completed and
active stages. Certificate checking measures separate Lean elaboration and
kernel replay, not execution of a runtime checker. Specialized normal
dispatch is timed end to end. The process timeout applies separately to
execution and replay. `--memory` samples the summed RSS of each process tree
every 20 ms; this is a sampled resident-memory peak, including shared pages
counted in each process. The pairwise variant disables batched geometry;
it retains classification reuse and assembly exclusions, and uses the original
refinement wall.

With a 15-second process budget, the simultaneous checker accepted all three
straight-stack fixtures. They cover distinct sections, coalescing sections,
and a composite stack with a nullified endpoint, an unused candidate, and an
escaping section. On the composite fixture the lift took 2,084 ms, certificate
production took 539 ms, and checking took 543 ms. The quantified computation
on the same original rows reached the time limit in all three fixtures.
These timings measure the local stack comparison.
[Recorded stages and memory samples](research/straight-stack-trials.jsonl)

The [current algebraic-arc trial sweep](research/algebraic-arc-general-trials.jsonl)
records stage boundaries and sampled process-tree RSS with a 15-second
process budget. All six forced-CAD executions still time out: three in
lifting and three in boundary-label construction. Normal dispatch completes
five inputs and times out on `icecream`. All six forced-CAD symbolic
certificates replay successfully. This records no hard-case completion
improvement; local arc specialization timings do not establish a global
postprocessing speedup. The [preceding sweep](research/boundary-label-current-trials.jsonl)
reached raw overlap on three lifts before arc specialization was integrated.

The earlier prototype's recorded [trial sweep](research/boundary-label-trials.jsonl) uses a
15-second process budget. All six forced-CAD executions time out: three
in lifting and three in raw overlap. Normal dispatch completes five inputs
and times out on `icecream`. All six forced-CAD symbolic certificates replay
successfully; replay does not establish runtime completion or a speedup.

On the [crossing fixture](research/boundary-label-crossing.json), the
[earlier prototype comparison](research/boundary-label-crossing-results.jsonl) takes
355 ms for batch production plus overlap and 1,479 ms for pairwise overlap.
Both complete forced runs take about 42.7 seconds; refinement and incidence
materialization dominate. These individual runs establish no end-to-end
speedup.

## Run

The Lake project uses the supplied Lean 4.36.0 installation. Python 3 uses only its standard library.

Dependencies (Mathlib and its transitive packages) are local path dependencies resolved from the directory in the `PHYSLIB_PACKAGES` environment variable, so the Lake builds of an existing local checkout are reused and Mathlib is not recompiled. Set `MATHLIB_NO_CACHE_ON_UPDATE=1` as well; it skips Mathlib's post-update olean-cache fetch, which does not apply to path dependencies. Both are needed for `lake update` and for the first `lake build` after a fresh clone. Sourcing `~/lean/env.sh` exports both, or set them yourself:

```sh
export PHYSLIB_PACKAGES="$HOME/lean/physlib/.lake/packages"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake build
lake env lean examples/Affine.lean
lake env lean examples/Plane.lean
lake env lean examples/QuadricIntersection.lean
lake env lean examples/QuarticIntersection.lean
python3 scripts/univariate.py examples/shared-roots.json
python3 scripts/univariate.py --quadratic-family examples/cusp.json --lean /tmp/Cusp.lean
lake env lean /tmp/Cusp.lean
python3 tests/test_certificates.py
lake env lean tests/ExecutableIsolation.lean
lake env lean tests/TopologicalSpecification.lean
```

The cusp input is `[[1], [], [0, 0, 0, -1]]`. It represents `y² − x³ = 0`. The command returns three base cells. For negative `x` the fiber is empty, at zero it is a point, and for positive `x` it consists of two points. The generated certificate identifies the exceptional parameter as the unique root of its projection polynomial in the reported rational isolating interval.

For ordinary univariate input, each array gives the coefficients of one polynomial in ascending power order. For example, `[-2, 0, 1]` denotes `x² − 2`. Empty arrays represent zero. Coefficients can be integers, finite decimals, or rational strings such as `"3/7"`. In family mode the arrays give `a`, `b`, and `c`, in that order.

The command emits JSON after Lean checks the generated certificate. Each section has a zero-based root index and an open rational isolating interval. Sector endpoints refer to these indices. A null endpoint denotes infinity in that direction. Sector samples are exact rational numbers. The sign vector follows input order and uses −1, 0, and 1. In family mode the entries correspond to `a`, `b`, `c`, and `b² − 4ac`. Save the certificate with `--lean` to inspect the exact polynomials and theorems corresponding to a report.

## Algorithms and trust boundary

The affine solver recognizes sums, negations, products of affine factors, and scalar multiplication. Projection retains vertical constraints and compares each unordered pair of distinct root functions. It removes duplicates and globally constant projections before recursion. Lifting orders roots at each base sample, merges coincident roots, and alternates sections with open sectors. The projection proof transports the root ordering to every point of the base cell, including lower-dimensional cells. Boolean evaluation then uses one sample per cell.

The general intersection solver uses `ExecutableIsolation.isolate`. Lean computes a squarefree part and a rational root bound, then bisects intervals using exact Horner bounds for the polynomial and its derivative. Lean proves that subdivision terminates and that the returned windows contain every distinct real root exactly once in order. This also works in the exact algebraic extensions used during lifting.

The older `scripts/univariate.py` certificate generator uses a common squarefree root polynomial and exact Bernstein coefficients. Lean checks the polynomial identities, the intermediate-value and monotonicity arguments, the absence of other roots, and each input sign. The Python generator computes candidate certificates, parses JSON, and renders reports. Its generated Lean certificate exports `CertifiedDiagram.diagram` and the ordered root table `CertifiedDiagram.cutTable`. Family certificates also contain `familyDiagram`, `fibers`, and `reportedKinds`.

## Planar decomposition

`Plane.solve ps` takes a finite list of nested polynomials, with the outer
variable in the second cylindrical coordinate. It constructs a
`Plane.Diagram ps` with a partition proof, sign invariance for every input
polynomial, and a sample and contractibility proof for every cell.
`Plane.solve_cell_model` gives a homeomorphism to a product of two intervals
or points. `Plane.solve_cylindrical` proves that horizontal projections of
any two cells are equal or disjoint. `Plane.solveOver` performs the
algebraic projection in an embedded coefficient field, such as ℚ or the
real algebraic numbers, before lifting over ℝ.

The default projection removes repeated factors from the product of the
nonzero inputs. It projects the leading coefficient and the resultant of
that squarefree polynomial with its vertical derivative. On open base
intervals, Lean proves that simple roots persist, that other roots cannot
enter the local root boxes or escape to infinity, and that the ordered
roots move continuously. Each input polynomial retains a fixed subset
of the root sections on that interval. A vertical homeomorphism matches
the moving roots to the sample fiber. At critical coordinates the
construction specializes every input before isolating its vertical roots,
including when the degree drops or a polynomial vanishes identically.

`Plane.Projection.ofBezout` accepts an alternative root polynomial,
a Bézout identity with a nonzero univariate right-hand side, and
divisibility witnesses for the inputs. `Plane.solveWith` produces the
same guarantees from this data. The example in `examples/Plane.lean`
certifies a repeated shared factor and a nullified vertical fiber.

To use supplied root isolations, construct a `Plane.LiftingData` for the
projection. Its `base` table covers the projection cuts. Its `fibers` table
provides the roots of the specialized input polynomials at the sample of
each base cell, including isolated critical coordinates. Each
`Univariate.CutTable` proves that its roots are strictly ordered and cover
all zeros of the nonzero polynomials. Lean handles zero specializations
and constructs the continuous lifting charts. `Plane.LiftingData.sample_eq`
proves that the samples of the lifted planar cells are the pairs of slice
samples computed directly from these tables.

## Quadric intersections

Use `Quadric.Equation K` with coefficients in the order
`zz, xz, yz, z, xx, xy, yy, x, y, constant`. A point in `Quadric.Space` is
`((x, y), z)`. For example, the sphere and equatorial plane are
`⟨1, 0, 0, 0, 1, 0, 1, 0, 0, -1⟩` and
`⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩`. The examples file proves that the
dispatcher returns a certified decomposition of their intersection.

- `Quadric.roots q r x y` is executable over the rationals. Its two-root result
  gives a center, denominator, and discriminant that specify the ordered pair
  of real heights exactly. `Quadric.roots_correct` verifies interpretation in
  ℝ along an ordered field embedding. `Quadric.fiber_correct` covers every real
  base point, including coincident equations, repeated roots, and full lines.
- `Quadric.decompose q r` gives the total decomposition, verified by
  `Quadric.decompose_correct`. The specialized solver `Quadric.solve?`
  tries the axis-separated, affine, and single-conic routes. Other inputs
  use `Plane.solve`. The examples include a mixed quartic projection
  that exercises the general route.
- `Quadric.decomposeRealAlg q r` takes coefficients in `RealAlg` and
  returns cells in real space. The more general `Quadric.decomposeOver ι q r`
  accepts any field embedded in ℝ. Its general route computes the
  elimination polynomials and the squarefree projection in that field.
- `Quadric.solve` also accepts an explicitly supplied
  `Plane.Diagram (Quadric.program q r).projection`, for example one
  produced by `Plane.solveWith`. The corresponding lifting theorem is
  `Quadric.solve_spec`.
- `Quadric.decomposeWith q r data` lifts checked projection and root
  certificates through to the 3D intersection. Lean verifies cell models
  as products of points, intervals, and full lines. It also verifies
  cylindrical projection onto the plane and onto the first coordinate.
  `checkedNullifiedLine` in the examples uses supplied root lists to
  certify an intersection that is an entire vertical line.
- `Quadric.decomposeComponents q r` labels the cells by their connected
  components using the mathematical closure-incidence relation.
  `Quadric.ClosureIncidence` accepts a Boolean table and a proof for the
  closure intersections it reports, including absence of intersection.
  `computeLabels` runs on the table alone, and `component_correct` proves
  that the union of the cells with a given label is the connected
  component of their samples.

The vertical decision tree first selects a nonzero quadratic coefficient when
one is available. Cancelling the second quadratic term gives a linear equation
in `z`. A nonzero slope fixes one height and reduces the remaining equation to
a polynomial of degree at most four in `x,y`. At a zero slope, the constant
remainder determines whether to test the first quadratic's discriminant. The
linear branch uses the determinant of the two linear equations and handles
vanishing slopes separately. Constant tests are discharged before planar
projection. The implementation describes real loci, including inputs whose
coefficients are embedded real algebraic numbers.

### Quadric stress examples

[The 12-panel plot gallery](examples/quadric-stress.pdf) includes a smooth
spatial loop, Viviani’s nodal curve, a circle with an isolated point, crossing
lines and circles, a shared plane, coincident spheres, and a near-tangent
sphere sweep. It also shows a mixed quartic projection and a degree drop
whose neighboring branches escape to infinity.

Run the existing quadric examples and regenerate the gallery with Lean,
NumPy, and Matplotlib.

```bash
source ~/lean/env.sh
lake build
lake env lean examples/QuadricIntersection.lean
lake env lean --run examples/QuadricStress.lean > /tmp/quadric-stress-inputs.json
python3 examples/plot_quadric_stress.py /tmp/quadric-stress-inputs.json examples/quadric-stress.pdf
```

`QuadricStress.lean` runs exact rational fiber assertions and checks
whole-locus theorems for the real CAD. It verifies the degree-drop projection
and proves that the disjoint spheres give an empty cell list. The full real
CAD is noncomputable. The renderer samples analytic parametrizations, checks
the samples against the two equation vectors emitted by Lean, and clips
unbounded branches to the plot windows.

## Quartic intersections

Use `Quartic.Equation.ofTerms` to supply sparse monomials. A term stores its
exponents in the order `x, y, z`, then its coefficient and a proof that
the exponents sum to at most four. For example, the term
`⟨2, 0, 2, -2, by decide⟩` denotes `−2x²z²`. A point in the real locus
has the form `((x, y), z)`.

- `Quartic.decomposeOver ι q r` accepts equations over a field embedded in
  ℝ. Use `decomposeRealAlg` for real algebraic coefficients or
  `decompose` for real coefficients. The coverage and uniqueness theorems
  are `decomposeOver_cover` and `decomposeOver_correct`.
- `decomposeOver_cell_model` gives a homeomorphism from each cell to a
  product of three points or intervals. `decomposeOver_cylindrical`
  verifies both lower-dimensional projections.
- `Quartic.solve` accepts a checked planar diagram for the embedded
  `Quartic.projection` polynomials. Build one from a
  `Plane.LiftingData` certificate. An optional `Quartic.SampleTables`
  argument supplies exact vertical root lists. `RootTable.ofCutTable`
  converts a checked univariate covering table by retaining its roots.
- `Quartic.solve_component_correct` checks connected-component labels
  from a supplied closure-incidence matrix. `decomposeComponents`
  defines the mathematical labels from the cell closures.

The decision program computes the common vertical divisor by testing its
leading coefficients and taking pseudo-remainders. It removes multiplicities
from the common divisor, and projects only the distinct nonconstant
coefficient tests that survive constant pruning. Each planar cell chooses
the same branch everywhere. A nonzero constant gives an empty fiber, a
linear root gives a height by division, and higher degrees use ordered
continuous root sections. When both equations vanish as polynomials in
`z`, the solver lifts the entire vertical cylinder.

The examples in this section check crossing lines defined by repeated factors,
an intersection with an entire nullified vertical line, and a degree drop
where the intersection leaves the fiber. These older entry points specify
the real root and closure operations mathematically. The executable entry
points are `ComputedInput.solve` and `ComputedInput.solveStrata`.

### Quartic stress examples

[The eight-panel quartic gallery](examples/quartic-stress.pdf) shows a
tacnode, a compact cusp, a four-height fiber with coalescences, four skew
lines with intersecting projections, three sheets meeting a nullified
vertical line, a branch that escapes at a degree drop, an oval with an
isolated point, and a smooth nonplanar loop.

Lean checks the entire locus and uniqueness of the covering cell for each
pair of equations. The renderer evaluates analytic parametrizations and
checks the sampled coordinates against both equations exported by Lean.
It clips unbounded curves and sheets to the plot windows.

Regenerate the PDF with Lean, NumPy, and Matplotlib.

```sh
source ~/lean/env.sh
lake build
lake env lean --run examples/QuarticStress.lean > /tmp/quartic-stress-inputs.json
python3 examples/plot_quartic_stress.py /tmp/quartic-stress-inputs.json examples/quartic-stress.pdf
```

## Lean entry points

- `Predicate.solveAffine?` accepts polynomial-expression predicates over `Fin n`. Its `some` result carries the guarantee of `Predicate.solveAffine_correct`. A `none` result means the recognizer could not compile this expression. An empty solution is represented by `some []`.
- `cad_correct`, `solve_correct`, and `Geometry.contractible_cell` give the affine partition, formula, and topology theorems. `Extension.solve_map` transports a computed decomposition along an order-preserving field embedding. In particular, rational samples certify regions containing irrational real points. `solve_realAlg` specializes the theorem to the real algebraic numbers embedded in ℝ.
- `Predicate.solveLine` dispatches a univariate formula to the affine recognizer or the mathematical arbitrary-degree root partition. `Predicate.solveLine_correct` covers both branches.
- `Quadratic.classify` uses only field arithmetic and comparisons. `Quadratic.locate` partitions universal coefficient space in the order `a,b,c`. `Quadratic.Family.trivialization` gives the parameter-preserving homeomorphism for a checked family diagram, including degree drops, repeated roots, and nullified fibers.
- `Expr.complexEquation` converts a complex equation into real predicates using a supplied coordinate ordering. `Expr.complexEquation_correct` proves equivalence to complex evaluation. This accepts embedded algebraic coefficients and splits products of complex factors before realification. A resulting nonlinear real predicate still needs a supported solver.
