# From the signed-memory witness to sets of integers

**Study 1.0.1 · 20 December 2026** · [Paper](Transfer.pdf) · [TeX](Transfer.tex) · [Rational check](check.py) · [Finite extraction in Lean](Extraction.lean) · [Dependency reports](axioms.txt)

Let $r_3(N)$ denote the maximum size of a subset of the first $N$ integers with no nonconstant three-term progression. The computer-assisted argument in this preprint gives

$$
\limsup_{N\to\infty}\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}
\le \sqrt{8\log_2(1/\lambda)} < 2.505332198192,
\qquad \lambda=580518449/10^9.
$$

In natural logarithms the corresponding upper bound is $2.085825874087$. The statement concerns the corrected v3 witness. It gives neither a lower bound on the optimal exponent nor a fixed-length asymptotic formula. The separate two-regime study uses a different rate.

The [parallel supplement](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/5e18f07b3280f962f0e73a31ec44f474aa077600/studies/integer-extraction) treats the original 19 marked knots and gives ten Lean algebra checks. This companion uses a finer mesh, a curvature allowance and a separate proof of discrete deletion. The two studies share the witness and the plateau identity.

## Correction to the ordinary rows

For $x\le0$ in an ordinary row the high interval is nonempty exactly when $h<\beta x$. At $x=0$ and $h=-0.007$, the point $y=0.499$ lies inside that interval. The earlier sentence omitting $h=0$ was false. The ordinary node loop calls the row function with zero incoming memory. The signed comparison keeps the full two-branch formula. No numerical formula or witness changed.

[HighInterval.lean](HighInterval.lean) checks the scaled integer criterion, the zero-memory implication and the explicit counterexample. See [its dependency reports](high-axioms.txt) and the real-variable derivation in §3.

## Where the proof obligations are discharged

| Step | Evidence | Scope |
|---|---|---|
| Clipped rows and signed comparison | Paper §§1–2 | Cancellation on the constant plateau. The indicator is strict at the negative-memory cutoff. The normalized proxy uses the square of the correction parameter. |
| Interpolation | Paper §3, [exact checker](check.py), [marked floors](marks.tsv) | All 67,915 ordinary nodes and 2,305 marked knots. The minimum scaled floor is 401434 and the curvature allowance rounds up to 270839. The paper bounds the intervening rows. |
| Volume, carries and height | Paper §4 | Pointwise comparison, measurable iteration, and a compact selection retaining at least half the volume for each depth. The torus sets contain progressions. |
| Sampling | Paper §5 | Independent Haar midpoint and step, then deletion of monochromatic starts. Take the interval limit at fixed depth before letting depth grow. |
| Discrete alteration | Paper §6, [Lean source](Extraction.lean) | All selections, interval lengths and positive layer counts. Each start costs at most its number of bad progressions. |

The full argument uses analysis on paper and exact rational computation. Lean formalizes the finite alteration and the scaled high-interval test. In particular no Lean declaration in this directory asserts an unconditional asymptotic bound. The exact checker adapts the earlier independent v3 verifier. Agreement between those programs would not constitute two independent proofs of the new comparison.

## Reproduction

Run the following from this directory with Python 3.12 and Lean 4.35.0. The only input is the unmodified v3 witness, either alongside the script in the portable package or two directories up in the repository. The script checks its SHA-256 before reading the coefficients.

~~~sh
python -I -B check.py
lean -j1 -DwarningAsError=true Extraction.lean > actual.txt
diff -u axioms.txt actual.txt
lean -j1 -DwarningAsError=true HighInterval.lean > high-actual.txt
diff -u high-axioms.txt high-actual.txt
sha256sum -c SHA256SUMS
tectonic Transfer.tex
~~~

The checker regenerates marks.tsv. The printed elapsed time depends on the host. Rebuilding the paper can change PDF metadata, so check the released PDF first. The computation uses exact rational comparisons. The printed ratio is a display value.

Original [witness and paper](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/eccc7982d36b3aa983d516314a73572f1943ba01), [endpoint correction](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/4fc81df/erratum), [proxy correction](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/tree/785182a/proxy) and [Gu's construction](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/313f0c257094b1c48ebd01b0a9d8598ae73de5a9/behrend-constant/PROOF.md).

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648). AI assistance was used for derivation, coding, verification and writing. This is an unrefereed preprint.
