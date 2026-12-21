# Behrend 4c v3 · Signed memory and conditional integer extraction

**20 December 2026 · [Signed row towers](studies/signed-rows/README.md)** · [Paper](studies/signed-rows/SignedTransfer.pdf) · [LaTeX](studies/signed-rows/SignedTransfer.tex) · [Lean](studies/signed-rows/Reduced.lean) · [Replay](studies/signed-rows/replay.py)

The conditional Lean theorem gives the eventual integer bound with base-two coefficient $2.505332199$ from two continuous row inequalities at $0.580518449$. Both tests are explicit arguments. Closing them for the corrected v3 candidate remains [open for review](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/issues/1). The 19-module development uses Mathlib and classical choice, separately from the original Lean suite. No optimality or peer-review claim is made.

| Evidence | What it establishes |
|---|---|
| [Cutoff](erratum/README.md) and [proxy](proxy/README.md) | Corrections to use with the preserved historical manuscript |
| [Finite comparisons](studies/signed-transfer/README.md) | Rational checks at specified nodes and knots |
| [Written extraction](studies/integer-extraction/README.md) | Argument for the particular candidate, including comparison between knots |
| [Formal transfer](studies/signed-rows/Catalogue.lean) | The implication for an arbitrary valid profile, with the two-test [sufficient criterion](studies/signed-rows/Reduced.lean) |

## Related studies and corrections

**Integer extraction · study 1.0.0.** The [new technical supplement](studies/integer-extraction/README.md) gives a [written argument](studies/integer-extraction/Transfer.pdf) for the corrected signed v3 witness through the integer bound $C_{4c}<2.505332198192$. An exact verifier checks the finite inputs, and Lean checks ten algebraic implications. The continuous comparison, geometric argument and sampling step remain under [review](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/issues/1). The earlier reports below retain their original scope.

**Refined mesh and finite extraction · Companion study 1.0.1.** The [companion paper](studies/signed-transfer/Transfer.pdf) proves a one-sided curvature estimate and uses 2,305 marked knots with the same corrected witness. Its [Lean theorem](studies/signed-transfer/Extraction.lean) counts monochromatic triples and returns one progression-free layer for every finite selection. [Reproduce the checks](studies/signed-transfer/README.md). Version 1.0.1 [corrects a missing zero-memory hypothesis](studies/signed-transfer/README.md#correction-to-the-ordinary-rows) and checks the endpoint test in Lean. The two arguments share the same construction. The full bound remains under review and has no end-to-end Lean proof.

**Common continuations.** The [terminal-set follow-up](studies/common-tail/README.md) gives an explicit forbidden progression for every common suffix point in the two example attempts. For the stated stationary return rule it bounds the volume rate by (1 + sqrt(2))/4. The result leaves coefficient 2 for integers open.

**Depth-three carry test.** Both extremizers of the paired relaxation fail the [adjacent-window carry test](studies/carry-test/README.md). The resulting upper volume rate is about 0.645285 for the specified stationary model. This bound is independent of the selector. It gives no upper bound on progression-free sets in general.

**Paired windows.** The [sharp bound and two-state examples](studies/paired-windows/README.md) locate the exact tolerance at which a relaxed model first permits a volume rate of 1/sqrt(2). The example at that threshold violates the original selector cancellation. The coefficient 2 for integers remains open.

**Conditional follow-up study 0.1.0.** The [two-regime comparison](studies/two-regime/README.md) tests a different profile at 0.580518528000 and proves a restricted upper volume rate of 0.68. Its integer application remains conditional. The v3 witness and corrections below retain their original scope.

**17 December 2026 · Verifier correction v1.0.3.** The [negative-child estimate](proxy/README.md) requires two powers of κ after normalization. The printed test and the old verifiers used three. Both implementations now check the stronger inequality. The pinned witness still passes at 28 millionths. A [regression](proxy/regression.py) tests rejection at 26 millionths. The [proof](proxy/Proxy.lean) and [two-page note](proxy/proxy.pdf) give the calculation. The historical manuscript and verification receipt refer to the earlier version. The subsequent signed-memory study addresses the continuous comparison and integer extraction.

**17 December 2026 · Correction to v1.0.1.** Read the [two-page corrigendum](erratum/cutoff.pdf) and [replay instructions](erratum/README.md) with the original paper. The archived manuscript and witness remain unchanged. For negative memory use the strict indicator $s<r$. The printed comparison at $s=r$ fails. The torus sets have positive volume and contain progressions. Progression-free integer sets are the intended result of the separate extraction step.

For the fixed rate $0.580518449$, the conversion lies strictly between 2.505332198191 and 2.505332198192. This gives no lower bound on the global constant. The new study gives the argument for passing from this witness to integers. The [Tao project snapshot](https://github.com/teorth/optimizationproblems/blob/e6cbdb9034b52774f4c79b1dab990a5b2ba7a340/constants/4c.md) marks the entry with an asterisk. The [two-regime preprint by Lewis](https://github.com/ZachL111/erdos-142/tree/29393e1f42d1cdb228e50ca50c3a28eb05492c03/two-regime-tower) separately reports 2.505331886. Neither report establishes optimality.

**Live table note, 21 December 2026.** The current [Tao 4c table](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md) lists later starred candidates smaller than \(2.505332199\), including Tir2026-4c, NW2026-4cR3, and Don2026-4c4. Those rows remain asterisked. This local note does not treat any of them as a refereed world record, and it does not change the conditional status of the v3 integer transfer. Erdős #142 remains open.

**Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, Washington, USA

## Proposed integer bounds in the signed-memory preprint

The displayed integer bounds depend on the full continuous comparison. The exact decimal conversion of the fixed rate can be checked separately.

$$
\lambda = \frac{580{,}518{,}449}{1{,}000{,}000{,}000} = 0.580518449,
\qquad
\lfloor 10^{12}\widehat{G}(T)\rfloor = 580{,}518{,}449{,}349,
$$
$$
C_{4c} \le \sqrt{8\log_2\!\left(\frac{1{,}000{,}000{,}000}{580{,}518{,}449}\right)} < 2.505332198192 < \mathbf{2.505332199} < 2.505332200,
$$
$$
C_{\mathrm{nat}} \le \sqrt{8\ln\!\left(\frac{1{,}000{,}000{,}000}{580{,}518{,}449}\right)} < 2.085825874087 < \mathbf{2.085825875}.
$$

The following comparisons use earlier fixed rates.
- **Kawane PR `#865` (`[Kaw2026b]`, earlier comparison):** `2.505332492*` ($\lambda = 0.580518375$, $\lfloor 10^{12}\widehat{G}(T)\rfloor = 580{,}518{,}397{,}616$) by **$\Delta\lambda = +7.40 \times 10^{-8}$** ($\Delta C_{4c} = -2.93 \times 10^{-7}$),
- **Donahue PR `#932` (`[Don2026-4c2]`):** `2.505332346*` ($\lambda = 0.580518412$, $\lfloor 10^{12}\widehat{G}(T)\rfloor = 580{,}518{,}420{,}292$) by **$\Delta\lambda = +3.70 \times 10^{-8}$** ($\Delta C_{4c} = -1.47 \times 10^{-7}$),
- **Donahue PR `#860` (`[Don2026-4c]`):** `2.505332615*` ($\lambda = 0.580518344$),
- **Gu PR `#840` (`[Gu2026]`):** `2.505333822*` ($\lambda = 0.580518040$),

## What changed in the proof

The [December 16 paper](paper/main.tex) is preserved as a historical source. Read the [written argument](studies/signed-transfer/Transfer.tex) for the signed comparison and the extraction. A cancellation in the constant part of the profile isolates the dependence on the incoming memory. The new marked interpolation uses an upper curvature bound of 100 on each smooth piece. It requires no global concavity assumption.

The two original verifiers below exercise the historical mesh with the corrected proxy. The [study instructions](studies/signed-transfer/README.md) add the refined mesh, finite alteration and dependency checks.

## Verification by study

The [core checker](checks/lean_core.py) compares the running Lean compiler's Git revision with the 4.35.0 release. It checks all [26 named dependency reports](checks/core-axioms.txt) in the original suite. Fifteen use no axioms and eleven use exactly `propext` and `Quot.sound`. These counts exclude the later studies. A valid declaration must compile silently. A placeholder must fail with exactly one `hasSorry` diagnostic at the expected site. Missing imports, extra errors and empty output cannot satisfy that test.

The [0.3.0 study package](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/releases/tag/two-regime-study-v0.3.0) combines the original two-regime calculations, paired windows and both carry studies. The [1.1.0 release](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/releases/tag/v1.1.0) adds the conditional transfer. The [ordinary-row correction](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/commit/a92b1513a04f16136eb9276b044c3c01719f4067) came afterward. For review, cite the commit you tested and the relevant study.

The [verification workflow](.github/workflows/ci.yml) runs four jobs. [View the runs](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/actions/workflows/ci.yml) and compare the commit before relying on a result.

| Job | What it checks | Limit |
| --- | --- | --- |
| Original suite | Lean solution modules, isolated challenge, rejected placeholder, witness controls and refined mesh | The [challenge template](lean/PalomarChallenge.lean) has six intentional `sorry` placeholders. The [solution](lean/PalomarSolution.lean) is separate. |
| Standalone Lean | Twelve files under `studies`, `erratum` and `proxy`, with 76 printed dependency reports | Standard axioms including choice are allowed here. The reports cover the named declarations. |
| Study arithmetic | All seven study manifests, 5,022 suffix examples per construction, original knots with two quadrature rules, joint receipt, residual gain, reflection, parity and all 89,617 ordinary rows | The [upstream comparison](studies/two-regime/README.md#replay-against-the-upstream-reference) is a separate replay. |
| Manuscripts | Build each tracked LaTeX source in a temporary directory and detect missing references and characters | Typesetting cannot certify mathematical statements. PDF bytes may vary between TeX distributions. |

The [signed-row workflow](.github/workflows/signed-rows.yml) separately compiles 19 modules when the study or its workflow changes on main. The conditional theorem still requires both continuous inequalities.

Run the [standalone checker](checks/lean_studies.py) from the repository root with Python 3.12, Git and elan. Use a clean Mathlib checkout at [56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with Lean 4.35.0. Omit `--cache` if all imports are already built. The checker builds Carry in a fresh directory before checking Reset.

```bash
python3 -I -B checks/lean_studies.py --cache PATH_TO_MATHLIB
```

The common-continuation obstruction assumes a stationary return rule. Applying the abstract recurrence to torus volume is a paper argument. The [signed-memory review](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/issues/1) and the [two-regime review](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/issues/2) track different analytic questions.

## Original witness and solution checks

```bash
# 1. Primary zero-float exact Fraction certifier + 8 adversarial negative controls (~68s build + controls)
python3 -I -B verify.py --dump-witness witness_n73728.json --controls

# 2. Zero-shared-code, zero-math, zero-float blind verifier + 8 blind adversarial negative controls (~11s)
python3 -I -B verify_independent.py --witness witness_n73728.json \
  --expected-sha256 273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc --controls

# 3. Zero-Mathlib constructive Lean 4.35.0 suite (strictly [propext, Quot.sound], zero Classical.choice)
cd lean
lake build
lake env leanchecker --fresh Solution
lake env leanchecker --fresh PalomarSolution
lake env leanchecker --fresh NonVacuity
lake env leanchecker --fresh AdversarialTests
python3 -I -B ../checks/test_lean_core.py
lake env python3 -I -B ../checks/lean_core.py
```

## Honest Verification Boundary & AI Disclosure

- Unrefereed preprint (**not peer reviewed**). AI coding, proof-engineering, and typesetting assistants were used under the direction, review, and independent verification of Alexander Stephen Donahue.
- The original Lean suite checks rational comparisons, finite algebraic identities and parameter conditions. Its tight-target test concerns the conversion of a fixed witness. The separate [Lean correction](erratum/Cutoff.lean) proves the endpoint obstruction under explicit local hypotheses.
- The $67{,}915$-node exact rational witness (`witness_n73728.json`, SHA-256 `273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc`) and all 19 mark knot integrals are verified independently by two zero-shared-code zero-float pure-Python `Fraction` verifiers.
- The [refined check](studies/signed-transfer/check.py) covers all 2,305 marked knots. The arguments between nodes and from the torus to integers appear in the new paper. **Erdős Problem #142 remains open.**

## Reproducible checksums

The repository manifest covers the exact Git bytes of every tracked file apart from the manifest itself. On a checkout without line-ending conversion, run `sha256sum -c CHECKSUMS.sha256` from the root. For the signed-row study, use the standalone [replay instructions](studies/signed-rows/README.md).

Use `python3 -I -B checks/tree.py` to check every Git blob at HEAD, including coverage of the tracked file list. This check ignores local edits. To update the manifest after staging changes, run the checker with `--staged --write`, stage the manifest and verify again with `--staged`.
