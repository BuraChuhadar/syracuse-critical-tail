# The critical tail of the ternary Syracuse density

**Uniform energy increments and a certified lower bound**  
Bura Chuhadar · Preprint · 16 December 2026

[Read the paper (PDF)](Syracuse-exact.pdf) · [Lean proof guide](Syracuse-exact/README.md) · [Verification record](Syracuse-exact/Verification.md) · [TeX source](Syracuse-exact/main.tex) · [Zenodo archive](https://doi.org/10.5281/zenodo.25314877)

Let $\rho$ be the density of the ternary Syracuse law with respect to Haar probability $m_3$ on the full ring of 3-adic integers. We prove that the increase of collision energy from one ternary digit to the next is uniformly bounded. A capped second moment then gives the exact tail formula

$$
\lim_{t\to\infty}t^2m_3\{\rho>t\}
=\kappa=\frac{4\int FB\,dm_3}{3\log 3-4\log 2}>0.54759.
$$

Here $F$ and $B$ are the two density contributions obtained by splitting on whether the first gap equals one or exceeds one. The coefficient is finite and positive. The decimal is a strict lower bound.

[Weaver, Sections 7 and 8](https://rstation.ai/problems/collatz/papers/146/v1) previously stated the exact asymptotic and a linear bound on total energy. The proof here controls individual energy increments and uses a two-branch identity. The results concern the random Syracuse law. They do not resolve the Collatz conjecture.

## Check the proof

| Statement | Lean declaration | Verification |
| --- | --- | --- |
| Exact tail with the integral formula | [Syracuse.exact_law](Syracuse-exact/Exact3.lean) | Standard Lean axioms |
| Uniform bound on energy increments | [Syracuse.energy_step_bound](Syracuse-exact/Exact3.lean) | Standard Lean axioms |
| Exact tail and strict numerical lower bound | [Syracuse.exact_certified](Syracuse-exact/Verified3.lean) | Also uses native evaluation for the level-17 integer certificate |

Start in [Syracuse-exact](Syracuse-exact/README.md#reproduce-the-lean-check) with Lean 4.36.0 and the pinned Mathlib revision. The proof guide includes instructions for checking the analytic results independently of the large finite computation. The [source manifest](Syracuse-exact/SHA256SUMS) is relative to that directory.

## Citation and license

Bura Chuhadar (2026). *The critical tail of the ternary Syracuse density*. Preprint and Lean 4 formalization, version 1.0.0. Zenodo. [doi.org/10.5281/zenodo.25314877](https://doi.org/10.5281/zenodo.25314877).

Use the DOI above to cite the exact files in [this release](https://github.com/BuraChuhadar/syracuse-critical-tail/releases/tag/v1.0.0). Zenodo also maintains a [DOI for all versions](https://doi.org/10.5281/zenodo.25314876). See the [citation metadata](CITATION.cff).

The paper and original code are released under the [Apache License 2.0](LICENSE). The included sources from Trevor Morris's formalization of Tao's mixing estimate retain their [upstream credits](Syracuse-exact/vendor/PROVENANCE.md) and [license](Syracuse-exact/vendor/LICENSE). The paper discloses AI assistance with the argument, calculation, formalization, literature search and writing.
