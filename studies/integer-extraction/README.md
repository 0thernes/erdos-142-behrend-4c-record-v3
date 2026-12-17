# A single moving endpoint for the signed Behrend tower

Technical supplement 1.0, December 17, 2026. See Transfer.pdf for the proposed computer-assisted proof and Transfer.tex for its source. The assertion concerns a limsup upper bound for the loss in the three-term construction. The full asymptotic in Erdős problem 142 remains open.

The witness and accompanying license come from [the signed v3 project](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/785182aff1b6a3ab93450a113e1a50b3d26dbe70). The cutoff at negative memory and normalization of the signed proxy use both corrections at that revision. Gu's construction and sampling proof are cited in the manuscript.

[Manuscript](Transfer.pdf) · [TeX](Transfer.tex) · [Exact arithmetic](cancel.py) · [Finite replay](cancel2.log) · [Algebra](Curvature.lean) · [Lean replay](lean-replay.log) · [Review question](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/issues/1)

## What to check

For the [corrected witness](../../witness_n73728.json) at $\lambda=580518449/10^9$, the proposed result is

$$
\limsup_{N\to\infty}\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}
\le\sqrt{8\log_2(1/\lambda)}<2.505332198192.
$$

This would give a lower bound on the sizes of progression-free sets. No claim of optimality or priority is made. The [strict cutoff](../../erratum/README.md) and [normalized loss](../../proxy/README.md) are essential. The plateau cancellation reduces the marked comparison to one moving endpoint. For the integer step the estimate on the measure of small gaps fixes the midpoint **inside the retained set** before integrating over steps. The 67,915 ordinary tests and 19 marked knots alone do not justify interpolation or the limiting argument.

## Replay

Run from this directory with Python 3.12. The finite check uses the standard library. The separate Lean step requires Git, elan with Lean 4.35.0 and built Mathlib at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. Replace PATH_TO_MATHLIB below with that checkout.

~~~text
python -I -B cancel.py ../../witness_n73728.json --extra
python -I -B replay.py --mathlib PATH_TO_MATHLIB --witness ../../witness_n73728.json --only lean
~~~

The first command checks exact rational witness inputs and two polynomial integration rules. The second command checks ten algebraic implications and their reported axiom dependencies. The derivation of the derivative bounds, treatment of jumps, volume induction, geometric exclusions and sampling argument remain written mathematics subject to independent review. This unrefereed supplement was prepared with AI assistance.
