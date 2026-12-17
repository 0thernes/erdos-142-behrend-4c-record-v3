# Two-regime transfer study · 0.1.0

**17 December 2026 · Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)**

[Two corrections and a volume barrier](rates/Joint.pdf) · [Source](rates/Joint.tex) · [Lean](rates/Joint.lean) · [Exact arithmetic](rates/direct.py)

[512-bin supplement](transfer/Retained.pdf) · [Source](transfer/Retained.tex) · [Lean](transfer/Retained.lean) · [Exact arithmetic](transfer/certificate.py)

[Reflection bounds](capacity/Reflection.pdf) · [Source](capacity/Reflection.tex) · [Finite alphabets](capacity/BoxBound.lean) · [Parity arithmetic](geometry/ParitySlices.lean)

## The result and its limits

For the usual base-two conversion, write C(λ) = √(8 log₂(1/λ)). Lower C is better. The reference is [Zachary J. Lewis's two-regime construction at d747596743ef](https://github.com/ZachL111/erdos-142/tree/d747596743effbbdb96fe55858a8ac78c483f1c5/two-regime-tower). It supplies the geometry, comparison method, parameters and reference verifier. The new calculations retain positive terms and test how much the lower comparison can gain. This study is separate from the signed-memory v3 witness and its corrections.

| Calculation | Rate λ | Strict upper endpoint for C(λ) | Evidence |
|---|---:|---:|---|
| Lewis input | 0.580518527690 | 2.505331885963318 | Original verifier and rational conversion |
| Fixed profile, 512 bins | 0.580518527940 | 2.505331884971360 | Positive residual in every bin |
| Recomputed joint profile | 0.580518528000 | 2.505331884733290 | 89,617 ordinary and 332 other inequalities |
| Desired threshold | 1/√2 | C = 2 exactly | Outside the two-branch bound below |

The two gains use different witnesses and cannot be added. The joint increase over the Lewis input is 3.10 × 10⁻¹⁰ in λ. Its integer interpretation depends on the continuous comparisons and the carry, height, trimming and integer-sampling arguments. No end-to-end Lean proof, priority claim, peer review or solution of Erdős #142 is asserted. This is a working research report prepared with AI assistance.

**Why the target needs a different idea.** Theorem 1 proves an upper volume rate of 17/25 for the stated class of interval transfers, even with history-dependent choices. At a nonpositive state both endpoint caps matter. The proof uses the function equal to 18/25 on nonpositive coordinates and 1 elsewhere. Lean checks the mass inequalities and the induction given domination of the recurrence. Identifying the concrete geometric recurrence with those hypotheses is explained in the paper. This is a restriction on a construction, with no upper bound on progression-free sets in general.

Theorem 2 also permits free levels that drop both endpoint caps while retaining the branch shape. If their upper density is at most 3/8, the upper rate is at most ((3/4)³(307/450)⁵)^(1/8), approximately 0.706889674. This still misses the required rate. Lean checks both local weights, the product induction and the exact eighth-power comparison. The limiting argument is on paper.

The reflection supplement treats two other restricted models. A maximum of K coordinate-additive heights on an odd alphabet of size m, with the all-pairs strict midpoint condition, admits at most K((m+1)/2)^d words. The parity lift with zero or one high coordinate under its stated height hypothesis has rate below 0.584. Its present bounds still leave dimensions 5 and 6 above the benchmark. The geometric slice argument is on paper. Lean checks the finite-alphabet proof and the arithmetic core of the parity estimates.

## Reproduce from this directory

Use Python 3.12 with its standard library. The following commands use no network access and require no copy of the original Lewis code. The last check reevaluates the full ordinary profile by direct integration. The optional sample mode of direct.py checks only ten rows.

~~~sh
python -I -B rates/audit.py
python -I -B transfer/certificate.py
python -I -B capacity/check.py
python -I -B geometry/grid.py
python -I -B rates/direct.py
~~~

The saved joint profile has SHA-256 f45542856edb5b41a26c17e0a19561f960d56cfccbb5012b5dc31bd746afc105. The witness must be paired with the [result](rates/joint-580518528000-result.json) and the corrections defined in the paper. The old row functional alone rejects it.

| Family | Tested | Failed with correction | Failed when omitted |
|---|---:|---:|---:|
| Ordinary | 89,617 | 0 | 88,802 |
| Marked | 50 | 0 | 50 |
| Pre-marked | 282 | 0 | 282 |

The minimum ordinary slack is greater than 2.2449 × 10⁻¹⁴. The two other minima exceed 1.2790 × 10⁻¹⁰ and 1.3700 × 10⁻¹⁰. These are residuals of exact inequalities. The diagnostic decimals are rounded for display. The 512-bin certificate has its own exact residual above 306338 × 10⁻¹⁸.

### Replay against the upstream reference

For a clean replay, obtain [verify.py](https://raw.githubusercontent.com/ZachL111/erdos-142/d747596743effbbdb96fe55858a8ac78c483f1c5/two-regime-tower/verify.py) as transfer/verify.py. Verify its SHA-256 before running it. The author's original file remains a separate dependency. Work in a disposable copy when regenerating the witness. No upstream source is modified. Use these shell commands from the study root.

~~~sh
echo "84c664f225da18904e753b2914ee212a08296e7578703f9590d191aa2f1b8d9b  transfer/verify.py" | sha256sum -c - &&
python -I -B transfer/verify.py --dump-witness rates/lewis.json &&
python -I -B transfer/profile_bounds.py &&
python -I -B rates/knots.py &&
python -I -B rates/joint.py 580518528000 &&
python -I -B rates/audit.py &&
python -I -B rates/direct.py
~~~

The original dump digest is 911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b. The joint builder replaces the ordinary row payments and integrates a step function in the Stage 2 planner in memory. It retains the upstream checks. The ordinary replay imports neither builder nor upstream evaluator. The knot replay uses the unmodified Stage 2 evaluator and adds one independently recomputed scalar afterward. This tests the correction separately while sharing the upstream base integrals. The upstream status lines print the original loose target. Use audit.py for the new conversion.

### Formal and typesetting checks

Use Lean 4.35.0 and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. In that Mathlib environment run the following commands with the study as the working directory and Mathlib on LEAN_PATH. Alternatively pass absolute paths to lake env lean in that project. Tectonic needs a TeX bundle.

~~~sh
for f in rates/Joint transfer/Retained capacity/BoxBound geometry/ParitySlices
do
  lean -j1 -DwarningAsError=true "$f.lean" || exit 1
done
for f in rates/Joint transfer/Retained capacity/Reflection
do
  tectonic "$f.tex" || exit 1
done
~~~

The Lean files report dependencies on standard Lean axioms only. Numerical witness verification is external to the kernel. In particular the finite tests do not prove the analytic implications or justify applying the integer conversion without its hypotheses.
