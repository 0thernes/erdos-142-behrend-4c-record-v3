# Signed row towers and the integer Roth number

[Paper](SignedTransfer.pdf) · [LaTeX](SignedTransfer.tex) · [Profile implication](Catalogue.lean) · [Two-function reduction](Reduced.lean) · [Review issue](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/issues/1)

**Conditional Lean proof · 20 December 2026.** For $\rho=580518449/10^9$, the conclusion for sufficiently large $N$ is

$$
r_3(N)\ge N\,2^{-2.505332199\sqrt{\log_2 N}}.
$$

Here $r_3(N)$ is Mathlib's `rothNumberNat N`. The first theorem requires a bounded, nonnegative subsolution positive at some state. The second gives a sufficient pair of row tests. Neither theorem supplies the continuous witness. The coefficient is rounded upward for the formal estimate. The numerical study and its finer decimal conversion have separate proof obligations.

## What a reviewer can falsify

Take a `Pair` of functions $f(x,h)$ and $H(t)$ with values in $[0,1]$ and $f(0,0)>0$. The integrals, base and extension are defined in [Volume](Volume.lean), [Marked](Marked.lean) and [Reduced](Reduced.lean).

* `Ordinary` requires the integral of the base row to be at least $\rho f(x,h)$ for **every** state with $-1/2\le x\le5/6$, $|h|\le7/1000$ and zero outgoing mark.
* `Marked` requires the translated integral of the extension to be at least $\rho^2 H(t)$ at **every** $0<t\le37/3450$.

An admissible point violating either inequality rules out that candidate. Verifying only sampled values cannot establish either universal inequality. The [negative-memory endpoint](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/4fc81dfcfb8edd4f568cd0121dee32a6474dfd18/erratum) and [normalized proxy](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/785182aff1b6a3ab93450a113e1a50b3d26dbe70/proxy) corrections apply to the signed v3 candidate.

## From a profile to integers

| Modules | Purpose |
|---|---|
| Asymptotic, GreenWolfMeasure, GreenWolfTorus, GreenWolfProduct, GreenWolfAsymptotic | Prerequisites for affine sampling, product measure and asymptotic estimates |
| Dilation | Controls distances after folding, with an integer dilation for the torus step |
| TraceBase, Trace, Trim | Extracts a compact potential from tagged rows with controlled loss |
| Rows, Encoder, Measurable, Lift, Aligned | Checks the signed geometry, carry constraints and alignment with the trace argument |
| Volume, Signed | Proves the row-volume recursion and propagates the subsolution to the integer interval |
| Catalogue, Marked, Reduced | Converts the coefficient, translates marked rows and constructs a profile from the two tests |

The torus inputs have positive volume and may contain progressions. The extraction conclusion concerns integer sets. Read the earlier [refined mesh](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/58dd2b93f7542e5b0a7ea0ac1306016c85e36aa4/studies/signed-transfer) separately.

## Reproduction

Use Git, Python 3.11 or later, elan and Lean 4.35.0. Start in this directory. The paper and all nineteen Lean sources are included. Mathlib is external. Use a fresh directory for the compiler output.

~~~sh
python3 -I -B replay.py --sources-only
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4
git -C ../mathlib4 checkout --detach 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd ../mathlib4 && lake exe cache get)
python3 -I -B replay.py --mathlib ../mathlib4 --out ../signed-rows-build
~~~

The first command checks the file set and SHA-256 digests only. The final command verifies the Mathlib commit, compiles serially with warnings as errors and compares the printed axiom sets. It writes logs and a success receipt in the output directory. This run trusts the supplied Mathlib build and its dependencies. It checks neither numerical tables nor publication priority. To regenerate the PDF in a separate copy after verification, run `tectonic --untrusted SignedTransfer.tex`. PDF metadata can vary.

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648). AI-assisted, unrefereed research. The asymptotic question in Erdős #142 remains open.
