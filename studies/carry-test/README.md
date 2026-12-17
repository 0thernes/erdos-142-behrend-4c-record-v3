# A depth-three carry test for adjacent windows

[Paper](Carry.pdf) · [LaTeX](Carry.tex) · [Lean](Carry.lean) · [Axiom report](axioms.txt) · [Earlier paired relaxation](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/77cc1f3ad953cd31c59484762f92d7220cac6bdc/studies/paired-windows)

**17 December 2026 · Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)**

The paired relaxation reaches the target volume rate 1/√2 at an exact selector tolerance. Its two-state example fails a direct carry test in the adjacent-window geometry. This note shows where it fails and gives a bound independent of the selector.

Use the terminal arc (1/6, 1/2), an unchanged direct tail and the reflected tail τ − 2X with τ the half vector, as in [Lewis's two-regime construction](https://github.com/ZachL111/erdos-142/tree/d747596743effbbdb96fe55858a8ac78c483f1c5/two-regime-tower). Pair first coordinates t and t + 1/2 within a parent. Let the two children have adjacent direct and reflected lengths (a,b) and (c,e). Here the lengths are measured before the branch change of variables.

If 2a + e > 1, two direct pieces of the first child and one reflected piece of the second child cover every residue in their sum. The terminal lifts 3/16, 11/48 and 1/12 sum to 1/2 and place the two endpoints at distinct coordinates. This gives an explicit forbidden carry regardless of window offsets. The target example has 2a + e = 5/4. The exact-cancellation extremizer has 2a + e = 29/24 on its active pair. Both therefore fail in this geometry.

If b > 0, safety also requires a + b + c + e ≤ 1. Combining the two tests gives the upper volume rate (2 + √10)/8 ≈ 0.645284708 for the stationary systems in the paper that exclude this carry at depth three from every state. The bound leaves open other terminal arcs, different branch systems, or constructions requiring a different exclusion rule. It gives no general upper bound for r₃(N).

## Verification

Use Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. With Mathlib on LEAN_PATH run the following from this directory, or pass the absolute source path to lake env lean in that Mathlib project.

~~~sh
lean -j1 -DwarningAsError=true Carry.lean
tectonic Carry.tex
~~~

The main Lean statements are CarryTest.mixed, CarryTest.last_reflected, CarryTest.midpoint, CarryTest.pair_bound and CarryTest.law_bound. The file works in real lifts. Its final theorem uses an abstract average that preserves upper bounds and an explicit condition excluding the constructed triple on each active pair. The identification with a given torus recursion and the passage to asymptotic rates are on paper.

This is an unrefereed research note prepared with AI assistance. It neither supplies coefficient 2 for integers nor resolves Erdős #142.
