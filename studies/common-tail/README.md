# A common continuation forces a carry

[Paper](Reset.pdf) · [LaTeX](Reset.tex) · [Lean](Reset.lean) · [Axiom report](axioms.txt) · [Exact examples](check.py)

Changing the terminal set does not rescue the two zero-offset examples in the [paired relaxation](../paired-windows/README.md). For any accepted continuation s at the common destination H, choose a real lift and set r = (τ − s)/2, where τ is the vector of halves. The following points are accepted by both example attempts.

| Point | First | Second | Suffix |
|---|---:|---:|---|
| P | 1/8 | 1/4 | s |
| Q | 23/32 | 7/16 | (s + r)/2 |
| R | 5/16 | 5/8 | r |

In lifts P + R − 2Q = (−1, 0, 0). The endpoints differ in the first coordinate. The two reflections of the midpoint return its suffix to s. Even a singleton continuation suffices.

## Scope

Consider the stationary adjacent-window law in the paper. Every reflected branch and every unpaired direct branch returns to H. The paired prefix can choose a child depending on the coordinate. A carry-free system with a nonempty continuation at H must send each point of H's paired prefix to a child with no reflected part and direct length at most 1/2 − h, where h is H's reflected length. Its upper volume rate is at most (1 + √2)/4, approximately 0.603553391. The standard conversion for coefficient 2 needs 1/√2.

This result trades the [previous test's](../carry-test/README.md) specific terminal arc for a common destination and stationarity. The proof does not cover all two-regime towers, arbitrary terminal-dependent transitions or general integer constructions. The integer target remains open. This is an unrefereed research note prepared with AI assistance.

## Verification

Use Lean 4.35.0 with Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679 on LEAN_PATH. In this study directory run the following in a POSIX shell. On Windows the LEAN_PATH separator is a semicolon.

~~~sh
lean -j1 -DwarningAsError=true -R ../carry-test -o Carry.olean ../carry-test/Carry.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -DwarningAsError=true Reset.lean
python -I -B check.py
tectonic Reset.tex
~~~

The Lean source imports the splitting and floor lemmas from Carry.lean. It checks the interval sweep, equality case, first-coordinate and suffix identities, and the growth implication for an abstract upper-bound-preserving average. The identification of those algebraic patterns with torus membership and Haar integration is on paper. The finite script tests both itineraries on rational suffix representatives. The Lean identities hold for every real coordinate.
