# A cutoff correction for the signed-memory Behrend tower

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 17 December 2026

[Correction paper](cutoff.pdf) · [LaTeX](cutoff.tex) · [Lean](Cutoff.lean) · [Axioms](lean-check.txt) · [Exact diagnostics](check.py) · [Output](verification.txt)

This note corrects the [16 December manuscript](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/blob/eccc7982d36b3aa983d516314a73572f1943ba01/paper/main.tex#L92-L100). It leaves the published witness unchanged. **The integer bound remains under review.**

1. Positive-volume torus sets contain nontrivial three-term progressions. The input to the height and random affine sampling arguments is a measurable tower. Progression-free integer subsets are the intended output.
2. In the [negative-memory branch](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/blob/eccc7982d36b3aa983d516314a73572f1943ba01/paper/main.tex#L147-L176) use the strict indicator $s<r$ for $h<0$. With the printed weak indicator, at $s=r$ and $h=-\kappa$, the left side is zero while the right side is strictly positive. The correction gives equality at the cutoff without changing the integrals. The [two-regime paper of Lewis](https://github.com/ZachL111/erdos-142/blob/29393e1f42d1cdb228e50ca50c3a28eb05492c03/two-regime-tower/main.tex#L973-L981) also uses the strict cutoff.
3. For the given rate $\lambda=0.580518449$ one obtains $2.505332198191<\sqrt{8\log_2(1/\lambda)}<2.505332198192$. The lower endpoint only constrains this conversion. No lower bound on the global extremal coefficient follows.

## Reproduction

Use Lean 4.35.0 with built Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies on LEAN_PATH. The Lean statements use a row depending on incoming memory through its lower endpoint and assume the displayed bounds on three quantities. The independent Python diagnostic checks the needed values against the [original witness](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/blob/eccc7982d36b3aa983d516314a73572f1943ba01/witness_n73728.json). Place the witness in the parent directory or pass its path with `--witness`.

~~~text
lean -j1 -DwarningAsError=true Cutoff.lean
python -I -B check.py --witness ../witness_n73728.json
tectonic cutoff.tex
~~~

The remaining continuum estimates, the height argument and transfer to integer sets require separate verification. The diagnostic does not repeat the complete nodal calculation. AI-assisted and unrefereed. [Erdős #142](https://www.erdosproblems.com/142) remains open.
