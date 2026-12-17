# A sharp volume bound for paired windows

[Paper](Pair.pdf) · [LaTeX](Pair.tex) · [Lean 4](Pair.lean) · [Kernel dependencies](axioms.txt) · [Earlier two-regime study](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/d5b695867cf365f88a5de291e002a742bf8f0b40/studies/two-regime)

**17 December 2026 · Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)**

Pair a reflected child at y with a direct child at −y/2. Their integration weights agree. In [Lewis's two-regime construction](https://github.com/ZachL111/erdos-142/tree/d747596743effbbdb96fe55858a8ac78c483f1c5/two-regime-tower) they receive the same outgoing type and class. For the effective selectors this gives 2z_D + z_R = 0. We keep the width conditions in equation (1) of the paper and relax this last equality to an upper bound ε. The state can carry arbitrary memory.

| Hypothesis | Conclusion for the relaxed model | Lean declarations in PairBound |
|---|---|---|
| ε = 0 | Sharp rate (6 + √105)/24 ≈ 0.676956282 | sharp_upper, attained_at_root |
| ε = 2/5 | Rate at most 353/500 = 0.706 | tolerant_pair, target |
| ε < √2 − 3/4 | Strict upper rate below 1/√2 | below_cutoff, strict_upper |
| ε = √2 − 3/4 | Sharp rate 1/√2 | threshold_upper, threshold_example |

**What the threshold means.** In this normalization an upper allowance of at least √2 − 3/4 is necessary before the paired model can supply the volume rate for coefficient 2. An explicit two-state example attains the threshold in the relaxation. Its active pairs have strictly positive weighted selector sum. The original cancellation argument cannot be invoked for this example. The missing step is a carry exclusion and height argument compatible with those pairs, or a construction outside the width and pairing hypotheses.

The examples attain the rates inside the abstract model. There is no claim that they implement the two-regime geometry, that this gives an integer lower bound with coefficient 2, or that Erdős #142 has been solved. This is an unrefereed study prepared with AI assistance. The numerical witness in the earlier study and its [open verification issue](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/issues/2) are separate.

## Reproduce

Use Lean 4.35.0 with Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. With Mathlib on LEAN_PATH, run the following from this directory. Alternatively run lake env lean on the absolute file path from that Mathlib environment.

~~~sh
lean -j1 -DwarningAsError=true Pair.lean
tectonic Pair.tex
~~~

The Lean development checks the inequalities, induction on depth, algebraic rates and explicit extremizers. It assumes upper-bound-preserving averages and the paired representation. Section 4 of the paper derives that representation from the intervals by substitution. Passage to asymptotic rates is a paper argument. The finite power estimates use only the standard Lean axioms shown in the build report. The study is independent of any precomputed numerical witness.
