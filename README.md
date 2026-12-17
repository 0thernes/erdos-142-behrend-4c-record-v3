# Behrend 4c v3 · Signed memory, cutoff and proxy corrections

**Integer extraction · study 1.0.0.** The [new technical supplement](studies/integer-extraction/README.md) gives a [written argument](studies/integer-extraction/Transfer.pdf) for the corrected signed v3 witness through the integer bound $C_{4c}<2.505332198192$. An exact verifier checks the finite inputs, and Lean checks ten algebraic implications. The continuous comparison, geometric argument and sampling step remain under [review](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/issues/1). The earlier reports below retain their original scope.

**Depth-three carry test.** Both extremizers of the paired relaxation fail the [adjacent-window carry test](studies/carry-test/README.md). The resulting upper volume rate is about 0.645285 for the specified stationary model. This bound is independent of the selector. It gives no upper bound on progression-free sets in general.

**Paired windows.** The [sharp bound and two-state examples](studies/paired-windows/README.md) locate the exact tolerance at which a relaxed model first permits a volume rate of 1/sqrt(2). The example at that threshold violates the original selector cancellation. The coefficient 2 for integers remains open.

**Conditional follow-up study 0.1.0.** The [two-regime comparison](studies/two-regime/README.md) tests a different profile at 0.580518528000 and proves a restricted upper volume rate of 0.68. Its integer application remains conditional. The v3 witness and corrections below retain their original scope.

**17 December 2026 · Verifier correction v1.0.3.** The [negative-child estimate](proxy/README.md) requires two powers of κ after normalization. The printed test and the old verifiers used three. Both implementations now check the stronger inequality. The pinned witness still passes at 28 millionths. A [regression](proxy/regression.py) tests rejection at 26 millionths. The [proof](proxy/Proxy.lean) and [two-page note](proxy/proxy.pdf) give the calculation. The historical manuscript and verification receipt refer to the earlier version. The continuous estimates and integer extraction remain under review.

**17 December 2026 · Correction to v1.0.1.** Read the [two-page corrigendum](erratum/cutoff.pdf) and [replay instructions](erratum/README.md) with the original paper. The archived manuscript and witness remain unchanged. For negative memory use the strict indicator $s<r$. The printed comparison at $s=r$ fails. The torus sets have positive volume and contain progressions. Progression-free integer sets are the intended result of the separate extraction step.

For the fixed rate $0.580518449$, the conversion lies strictly between 2.505332198191 and 2.505332198192. This gives no lower bound on the global constant. The integer application remains under review. The [Tao project snapshot](https://github.com/teorth/optimizationproblems/blob/e6cbdb9034b52774f4c79b1dab990a5b2ba7a340/constants/4c.md) marks the entry with an asterisk. The [two-regime preprint by Lewis](https://github.com/ZachL111/erdos-142/tree/29393e1f42d1cdb228e50ca50c3a28eb05492c03/two-regime-tower) separately reports 2.505331886. Neither report establishes optimality.

**Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, Washington, USA  
**Contact:** `0_0@0thernes.art`

## Candidate integer bounds, conditional on the continuous argument and transfer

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
and recovers **$>99.5\%$** of the true 2D $(x, h)$ continuum eigenvalue ceiling ($\approx 0.5805184508$).

## Four Synergistic Breakthroughs

1. **Nonzero Marked-State Memory $h'(x, t') = \sigma' h_m(t')$:** Replaces zeroing $h' = 0$ on $t' > 0$ with $h_m(t') = 2c_0(1 - t'/T)$, $c_0 = -9/20{,}000 \ge -\kappa x_{\min}/2$, preserving both Lemma 1 and Lemma 2 while inducing an asymmetric marked lower floor $p_{\min}(\sigma, t) = \sigma c(t)$ and keeping $H(t)$ purely 1D.
2. **Exact Localized $\chi$-Support & Signed Linear-Density $\chi$-Triangle $\Psi_{\chi,\pm}(s, h)$:** Eliminates all spurious $\chi$-loss on $x \le x_*$ (low branch) and $0 < x \le x_{\dagger,+}$ (high branch), tightens the $h < 0$ density by $4.5\%$ via $W(u) \le W(A_r) - m_{\chi,-}(A_r - u)$, and completely eliminates the $9/40{,}000$ upward derivative jump at $x_*$ via $f_h(r^-) \ge f_h(r^+)$.
3. **Quadratic Concave Slope Envelope $0 \le W'(s) \le b_0 + b_1 s + b_2 s^2$:** Replaces the global affine envelope with $1.0855 - 0.4335s - 1.9735s^2$ ($33\times$ tighter at $A_{\mathrm{lo}}$), dropping both $t^3$ and $t^4$ with zero shift on $h < 0$.
4. **Jointly Re-Optimized Grid at $n = 73{,}728$:** $j_0 = 27{,}172$, $j_1 = 31{,}050$, $q = 666 = 18 \times 37$, $\kappa = 7/1{,}000$, $d_0 = 27/12{,}500$, $c_0 = -9/20{,}000$, $\Lambda - \lambda = 8 \times 10^{-10}$, decoupled marked boundary $\Delta_H = 3.16 \times 10^{-5} \le 1/25{,}000$, and closed-form concavity $\Phi''(t) < 0$ including the $c'(t)$ lower-boundary term.

## Independent Verification Commands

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
lake env lean VerifyAxioms.lean
```

## Honest Verification Boundary & AI Disclosure

- Unrefereed preprint (**not peer reviewed**). AI coding, proof-engineering, and typesetting assistants were used under the direction, review, and independent verification of Alexander Stephen Donahue.
- The original Lean suite checks rational comparisons, finite algebraic identities and parameter conditions. Its tight-target test concerns the conversion of a fixed witness. The separate [Lean correction](erratum/Cutoff.lean) proves the endpoint obstruction under explicit local hypotheses.
- The $67{,}915$-node exact rational witness (`witness_n73728.json`, SHA-256 `273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc`) and all 19 mark knot integrals are verified independently by two zero-shared-code zero-float pure-Python `Fraction` verifiers.
- The continuous estimates and integer extraction are separate obligations. **Erdős Problem #142 remains open.**

## Reproducible checksums

The current manifest uses Git blob bytes. Six original Lean and metadata entries were hashed after Windows line-ending conversion. Their Git content is unchanged. On a fresh checkout, run `sha256sum -c CHECKSUMS.sha256` from the repository root.
