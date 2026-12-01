import Lake
open Lake DSL

/-!
# Lake configuration

Dependencies (Mathlib and its transitive packages) are resolved as local path
dependencies from the directory given by the `PHYSLIB_PACKAGES` environment
variable, e.g. `<physlib checkout>/.lake/packages`:

    export PHYSLIB_PACKAGES="$HOME/physlib/.lake/packages"
    export MATHLIB_NO_CACHE_ON_UPDATE=1
    lake build

`PHYSLIB_PACKAGES` reuses the Lake builds already present in that checkout,
so Mathlib is not downloaded or recompiled. If it is not set, dependencies
are expected in the standard location `.lake/packages/<name>` inside this
repository instead.

`MATHLIB_NO_CACHE_ON_UPDATE=1` is needed for `lake update` and for the first
`lake build` after a fresh clone: it skips Mathlib's post-update hook that
fetches its olean cache, which cannot be used while Mathlib is a local path
dependency.

The nine packages required here are the (path-local) transitive dependencies
of Mathlib; requiring them at the root overrides the Git sources Mathlib
itself declares, so Lake never clones or rebuilds them.

`lake-manifest.json` is generated from this file and the environment, and is
therefore gitignored (it contains machine-local resolved paths).
-/

/-- Directory that contains the dependency packages (Mathlib et al.). -/
unsafe def packagesDir : System.FilePath :=
  match unsafeIO (IO.getEnv "PHYSLIB_PACKAGES") with
  | .ok (some dir) =>
      if dir.isEmpty then System.FilePath.mk ".lake/packages"
      else System.FilePath.mk dir
  | _ => System.FilePath.mk ".lake/packages"

/-- A path dependency located in `packagesDir`. -/
unsafe def localDep (name : Lean.Name) : Dependency := {
  name, scope := "", version := .none,
  src? := some (.path (packagesDir / name.toString (escape := false)) false),
  opts := {}
}

@[package_dep] unsafe def mathlib : Dependency := localDep `mathlib

@[package_dep] unsafe def plausible : Dependency := localDep `plausible

@[package_dep] unsafe def LeanSearchClient : Dependency := localDep `LeanSearchClient

@[package_dep] unsafe def importGraph : Dependency := localDep `importGraph

@[package_dep] unsafe def proofwidgets : Dependency := localDep `proofwidgets

@[package_dep] unsafe def aesop : Dependency := localDep `aesop

@[package_dep] unsafe def Qq : Dependency := localDep `Qq

@[package_dep] unsafe def batteries : Dependency := localDep `batteries

@[package_dep] unsafe def Cli : Dependency := localDep `Cli

package certified_topology where
  version := v!"0.1.0"

@[default_target]
lean_lib CertifiedTopology
