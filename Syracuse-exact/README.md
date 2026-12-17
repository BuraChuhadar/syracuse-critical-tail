# The critical tail of the ternary Syracuse density

**Uniform energy increments and a certified lower bound**  
Bura Chuhadar · Preprint for review · 16 December 2026

For independent gaps with probability $2^{-j}$ at each positive integer $j$, let $D_i$ be the sum of the first $i$ gaps. The random series $Z=\sum_{i\ge1}3^{i-1}2^{-D_i}$ converges in the 3-adic integers. Write $m_3$ for normalized additive Haar measure on the entire ring, and $\rho$ for the density of its law. The main theorem is

$$\lim_{t\to\infty}t^2m_3\{\rho>t\}
=\kappa=\frac{4\int FB\,dm_3}{3\log3-4\log2}>0.54759.$$

Here $F$ and $B$ are the full-Haar contributions from the events that the first gap equals one or exceeds one. Section 2 gives the two formulas. The integral is finite and positive. The decimal is a strict lower bound. No numerical upper bound on $\kappa$ is claimed.

## Where to start

| File | Declaration in namespace `Syracuse` | Result |
| --- | --- | --- |
| [Exact3.lean](Exact3.lean) | `exact_law` | From the actual product law to a density, a finite overlap and a positive finite limit. |
| [Exact3.lean](Exact3.lean) | `coefficient` and `tail_exact` | Explicit integral formula and convergence to that real number. |
| [Exact3.lean](Exact3.lean) | `any_exact` | Invariance of the result under choice of density representative. |
| [Exact3.lean](Exact3.lean) | `energy_step_bound` | A uniform upper bound on the energy added by one more ternary digit. |
| [Verified3.lean](Verified3.lean) | `exact_certified` | The exact result with the strict numerical bound and the eventual strict inequality. |
| [Verification.md](Verification.md) | Local replay record | Compiler, source revisions, theorem statements and axiom reports. |

The existence and energy theorems have no mathematical hypotheses or proof placeholders. Their only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The quantitative theorem additionally trusts the native compiler and runtime for the large finite evaluation in [Certificate.lean](Certificate.lean).

## Proof guide

1. **The random law.** `Iid3`, `Series3`, `Haar3`, `Law3`, `Branch3`, `Averages3`, `Mixing3`, `Converge3`, `Unique3`, `Fields3`, `Model3` and `Actual3` construct the distribution and identify its density. The formal input is the mixing estimate proved in the bundled upstream sources.
2. **One energy increment.** `Words3`, `Pull3`, `Operator3` and `Block3` build finite transfer sums and split them after the last maximum of the affine multiplier. `Distinct3` and `Quiet3` control the contribution after the maximum by numerator spacing. `TiltBase3`, `Cutdown3` and `Rate3` use contraction and mixing with exponent eight for the first absolute moment. `Tilt3`, `Spacing` and `PeakBound3` bound the part before the split. `Weighted3` and `Uniform3` sum their contributions. `Energy3` proves the orthogonality identity and uses Fatou's lemma to obtain the finite overlap.
3. **The limiting coefficient.** `PairLaw` verifies the distributional identities for the actual density. `Kernel3`, `Pair3` and `Effects3` prove estimates for capped second moments and the mean excess. `Extrema` propagates extremal limits to all positive dilations. `Flux`, `FluxLimit` and `Renewal3` identify the common limit and recover the unsmoothed tail using monotonicity. `Exact3` specializes these results to the random series, proves strict positivity, and identifies the coefficient without any numerical certificate.
4. **The certified lower bound.** `Complete3` proves the limsup estimate separately and specializes it to a convergent tail via `if_convergent`. `Verified3` supplies the proved convergence. The threshold $M_{17}\ge2.241492$ uses `passes 16`, where index 16 corresponds to modulus $3^{17}$. A floating-point hint may propose an integer $y$, but a nonzero contribution requires the exact natural-number comparison $2^{130}y^5\le x^8$.

[Weaver's manuscript](https://rstation.ai/problems/collatz/papers/146/v1) previously stated the exact asymptotic using the countable branch interaction. This package gives a proof via uniform individual energy increments and two branches. The main Lean proof has no dependency on Weaver's renewal formula. Section 10 compares the normalizations on paper. Convergence of the individual energy increments and the behavior of integer Collatz trajectories are outside these claims.

The 33 Lean modules under [vendor](vendor/PROVENANCE.md) come from [Trevor Morris's tao-collatz](https://github.com/gotrevor/tao-collatz/tree/907302e6dcf796ad64261d668b18b12fecdd7096) under the [Apache 2.0 license](vendor/LICENSE). The estimate is Proposition 1.14 of [Tao's paper](https://arxiv.org/abs/1909.03562). The manuscript includes references and an AI assistance disclosure.

## Reproduce the Lean check

Use Lean 4.36.0 with Lake and leanc, Git and Python 3.10 or newer. The toolchain file pins Lean and the Lake file pins mathlib. From this directory in PowerShell, with elan installed, run

```powershell
$env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
lake update
$imports = Get-Content -LiteralPath .\modules.txt
lake exe cache get @imports
lake env py -3 replay.py --jobs 3
```

Use a short working path on Windows. Downloading the pinned dependencies requires network access. The replay uses Python's standard library. It builds the 33 bundled dependencies and 50 project modules into a temporary directory, compiles the finite table code with `leanc`, loads it for `Certificate.lean` and checks the axiom reports. Allow several gigabytes of memory and tens of minutes. Reduce `--jobs` on machines with less memory. The expected final line starts with `PASS Syracuse.exact_certified 83 modules in dependency closure`. A plain `lake build` skips this verification.

- To prove the positive finite limit, its formula and the uniform energy-increment bound using only standard axioms, run `lake env py -3 replay.py --analytic`. This mode stops at `Exact3` and never imports `Certificate`. The expected success line starts with `PASS Syracuse.exact_law 78 modules in dependency closure`.
- For repeated runs only, `--prebuilt-tao PATH` accepts a separately compiled upstream tree with source and object files side by side. It compares source text after line-ending normalization and checks for the objects. It trusts that those objects were built from the matching sources. Omit this option to compile the bundled files directly.
- The tested system was x86-64 Windows. On systems with the `python3` launcher, substitute it for `py -3`. Other platforms have not been tested.

## Independent numerical calculation

From `crosscheck`, use a compiler with unsigned 128-bit integers, such as 64-bit GCC. Keep assertions enabled.

```powershell
g++ -O3 -std=c++17 -Wall -Wextra -Werror levels.cpp -o bounds.exe
.\bounds.exe | py -3 evaluate.py
```

For a shorter check, run `Get-Content moments.txt | py -3 evaluate.py`. Each line gives the level, lower numerator, upper numerator and common denominator. The C++ code propagates intervals at scale $2^{36}$. The Python code checks the law modulo nine, brackets roots with integer comparisons, bounds logarithms by convergent series and rounds the expression outwards.

At level 17, the moment lies in [2.241493294, 2.241493386]. The interval [0.547590675, 0.547590704] encloses only the optimized lower-bound expression. It gives no upper bound on the tail coefficient. Lean uses the weaker moment threshold 2.241492 and the fixed parameter 678/1000. It reads no C++ or Python calculation output.

## Manuscript and file integrity

Run `pdflatex main.tex` twice from this directory. The figure `levels.pdf` is included. To regenerate it, install ReportLab 4 and run `py -3 crosscheck/figure.py`. The file `SHA256SUMS` lists all distributed source-package files except the manifest itself.

