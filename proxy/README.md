# Corrected negative-child estimate

17 December 2026 · Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648)

[Two-page note](proxy.pdf) · [Source](proxy.tex) · [Proof](Proxy.lean) · [Lean output](lean-check.txt) · [Regression](regression.py) · [Output](regression.txt)

The [original profile and the third condition of the envelope proposition](https://github.com/0thernes/erdos-142-behrend-4c-record-v3/blob/eccc7982d36b3aa983d516314a73572f1943ba01/paper/main.tex#L148-L168) use inconsistent powers of $\kappa$. For $s>0$, the unmarked low child has $h'=-\kappa s$. Dividing the linear loss by $|h'|$ leaves $c_{\rm cub}\kappa^2 y^2$ in the last term. The earlier formula had an additional factor of $\kappa$. With $u=|A_{\rm lo}|$ the corrected sufficient test is

$$
\frac{\rho_S+\max(\varepsilon_+,\varepsilon_-)\kappa u+c_{\rm cub}\kappa^2u^2}{2\lambda}\le\varepsilon_-.
$$

For this witness the left side rises from about $0.00002446237$ to $0.00002714457$. The allowed value is $0.000028$. The original cubic powers in the unnormalized integrals remain in place. The witness bytes and rate are unchanged.

## Reproduce

Run from the repository root with Python 3.12 and Lean 4.35.0. The proof needs only Std. The full witness construction is computationally expensive.

~~~sh
lean +leanprover/lean4:v4.35.0 -j1 -DwarningAsError=true proxy/Proxy.lean
python -I -B proxy/regression.py
python -I -B verify.py --controls
python -I -B verify_independent.py --witness witness_n73728.json --expected-sha256 273f0c2e220721a35fcfe86e580237ee57ccaa78a8995b7ab9031c005ad12fdc --controls
~~~

The regression changes only the negative tolerance in memory to $0.000026$ and requires both implementations to reject it specifically at the proxy condition. The Lean file proves the normalized identity, the isolated rational loss bound under its stated hypotheses and the strict numerical comparisons. The residual bound is supplied by the profile calculation. This estimate does not cover the other envelope terms or the transfer to integers. The archived manuscript and its receipt describe the earlier revision. This AI-assisted note is unrefereed.
