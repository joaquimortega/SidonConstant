# Guide for implementers
Replace the `sorry`s of your files by proofs, following `blueprint/Mx_*.md`. Statements are frozen at tag `scaffold-reviewed`
(`python3 scripts/check_statements.py scaffold-reviewed .` must report no change). You may add helper lemmas (private, or with a docstring) and
split files. If a frozen statement is false, unprovable or has an unused hypothesis, stop on it and report precisely; never weaken it.
No sorry left in what you report as done, no axiom, admit, native_decide, `maxHeartbeats` above 800000, no linter suppression
(`set_option linter…`, `have _ := h`, `_h`): fix the code. Search Mathlib and `.lake/packages/TauCeti` first; sibling projects
(only finished projects; Apache-2.0) may be copied with a provenance line.
Record deviations in "Implementation notes" at the end of the module document; mistakes of the *paper* there too, tagged NOTEBOOK.
Mechanics: work only in your own worktree and branch; build single modules with `scripts/lbuild SidonConstant.Name` (memory-capped,
waits for a free slot; never plain `lake build`, never `lake update/clean/cache`); never modify `.lake/packages`, `Defs.lean`, `BohnenblustHille/` or sibling
projects. Scratch files in `scratch/` (gitignored). Stage files by name, commit often (a usage limit may interrupt you), do not push. Commit messages end with
`Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`.
Final report: per declaration proved / not proved (why), statement problems, last build lines, check_statements output.

Practical notes.
* The build lock is shared by all agents, so a build may wait. Work on scratch files that import only the module you need
  (`scripts/lbuild --file scratch/x.lean`), prove several lemmas per round, and use `sorry` for the parts not yet done. Do not poll in tight loops.
* Results of other modules (still `sorry` there) may be used as black boxes through their statements. Do not edit files of other modules; if you need another
  statement from them, prove it as a private helper in your file, or report it.
* Files use the module system (`module`, `public import`, `@[expose] public noncomputable section`). A lemma that is an unknown identifier is often
  missing a `public import` of the Tau Ceti file that contains it.
* The linters of `lakefile.toml` must be silent in your files: no unused variables, no `simp` warnings, lines ≤ 100, no `Classical` decidability remarks.
* If you cannot finish something, say exactly which declarations still contain `sorry`. An honest partial result is useful; a hidden gap is not.
* Keep commands short: build one module, not everything; run independent non-Lean commands in parallel.
* Follow the written proof: it is the argument of the paper wherever the paper is correct. If you find a much shorter proof, still formalize the written one unless it is
  wrong or not reasonably formalizable, and describe the shorter one in "Implementation notes" (tag SIMPLIFICATION).
* Work in pieces: put each hard lemma in its own scratch file importing only what it needs, so that independent pieces are checked separately and quickly.
* The `.lean` files are the source of the statements. Common library: `.lake/packages/AnalysisToolkit/INDEX.md`.
* `eLpNorm` is `∞` on functions that are not a.e. strongly measurable.
* All packages are shared by several projects. Lean and Lake are run only through `scripts/lbuild`, from your worktree; never `cd` into `.lake/packages` or its targets to run `lake`. If a Tau Ceti module that you
  import is not compiled, the build fails with "read-only file system": do not try to get around it; report the module name and use something else meanwhile.
* Stop only processes that you started. Do not touch other folders of `/data/lean/papers-lean`.
* `BohnenblustHille/` is vendored: never edit it. If you need one of its private lemmas, copy it as a private lemma with the comment "from BohnenblustHille/File.lean".
* **Forbidden** in the proofs (they would make the paper trivial): `BohnenblustHille.bohnenblustHille`, `theorem1`, `corollary1`, `theorem2`, `formula10`, `sidonConst_one`, `exists_sidonConst_le_pow_mul`, `eventually_mul_sqrt_le_bohrRadius`, `exists_tendsto_zero_le_bohrRadius_div` of the namespace `BohnenblustHille`. Inside `namespace SidonConstant` with `open BohnenblustHille` some names exist twice: write the full name. Forbidden too, as patterns to copy, are the private lemmas of `BohrRadiusLower.lean` `sidonConst_le_mul_sqrt_choose_div`, `pow_mul_sidonConst_le_of_sq`, `pow_mul_sidonConst_le`, `pow_mul_sidonConst_le_of_two_le`, `tendsto_pow_mul_sidonConst_zero`. The files of M7–M9 open the namespace with `hiding` these names. `SidonConstant.sidonConst_one` has a direct proof. The same holds for three other vendored results: `sum_sqrt_sum_classCard_mul_le` (it contains a stronger Lemma 3), `bayart` and `sum_sqrt_sum_sq_norm_coeff_le` (they replace Theorem 3).
