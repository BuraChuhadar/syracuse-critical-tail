# Verification record

**16 December 2026 · The exact limit and the certified numerical bound both passed.**

## What the check establishes

The declarations below use the product of independent geometric gaps and additive Haar probability on the full 3-adic ring. The series is measurable and convergent, and its pushforward has the specified density. The coefficient is an explicit positive real number. Its defining integral has a separate proof of integrability, which rules out a spurious value from the totalized real integral.

- `Syracuse.exact_law` proves the existence, finiteness, positivity and formula for the limit with no hypotheses. The result is independent of the density representative by `Syracuse.any_exact`.
- `Syracuse.energy_step_bound` proves a single upper bound for every increase of the collision energy. This says nothing about convergence of the individual increases.
- `Syracuse.exact_certified` adds the strict lower bound and its eventual version. It is the only main result here that needs the level-17 decision.

The existence proof uses the two-branch identity. It assumes neither a renewal theorem nor a weak tail estimate. Comparison with the countable formula of [Weaver, Section 8](https://rstation.ai/problems/collatz/papers/146/v1) is given in the manuscript. It is outside the Lean statement.

## Exact theorem

From [Exact3.lean](Exact3.lean), inside namespace `Syracuse`

```lean
noncomputable def coefficient : ℝ :=
  4 * (∫ x, front x * back x ∂H) / (3 * Real.log 3 - 4 * Real.log 2)

theorem exact_law :
    (∀ a : ℕ → ℕ, HasSum (term3 a) (series3 a)) ∧
    Measurable density3 ∧ Integrable density3 H ∧ (∀ᵐ x ∂H, 0 ≤ density3 x) ∧
    gaps3.map series3 = H.withDensity (fun x => ENNReal.ofReal (density3 x)) ∧
    Integrable (fun x => front x * back x) H ∧
    0 < coefficient ∧
    Tendsto (fun t : ℝ => t^2 * H.real {x | t < density3 x}) atTop (𝓝 coefficient) :=
  ⟨fun a => (summable3 a).hasSum, measDensity, full_density.2.1, full_pair.nn,
    cylinder_eq_law density3 full_density.2, finite_overlap, coefficient_pos, tail_exact⟩
```

## Numerical theorem

From [Verified3.lean](Verified3.lean), in the same namespace

```lean
theorem exact_certified :
    (∀ a : ℕ → ℕ, HasSum (term3 a) (series3 a)) ∧
    Measurable density3 ∧ Integrable density3 H ∧ (∀ᵐ x ∂H, 0 ≤ density3 x) ∧
    gaps3.map series3 = H.withDensity (fun x => ENNReal.ofReal (density3 x)) ∧
    Integrable (fun x => front x * back x) H ∧
    54759/100000 < coefficient ∧
    Tendsto (fun t : ℝ => t^2 * H.real {x | t < density3 x}) atTop (𝓝 coefficient) ∧
    ∀ᶠ t : ℝ in atTop, 54759/100000 < t^2 * H.real {x | t < density3 x} := by
  obtain ⟨hs,hm,hi,hp,hl,hf,_,ht⟩ := exact_law
  obtain ⟨bound,ev⟩ := if_convergent ht
  exact ⟨hs,hm,hi,hp,hl,hf,bound,ht,ev⟩
```

## Reproduction

The verification was run locally in two stages on x86-64 Windows. See [README.md](README.md) for the complete replay instructions.

1. Using the pinned mathlib revision, Lean compiled all 33 required upstream modules from the bundled sources. The build used the upstream option `-DautoImplicit=false`. Their source bytes agree with the earlier pinned source manifest. No upstream module reported a proof placeholder during compilation.
2. A clean run of the packaged `replay.py --prebuilt-tao PATH --jobs 4` rebuilt all 50 project modules in a new empty object directory. Its search path included the pinned dependencies and a separate tree holding only the newly compiled upstream modules and matching sources. This run regenerated the integer table code, reran the native decision, checked the required axiom reports and returned success. The elapsed time below is for this stage alone.

```text
Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
tao-collatz 907302e6dcf796ad64261d668b18b12fecdd7096
PASS Syracuse.exact_certified 83 modules in dependency closure, 431.6 seconds
```

Source traversal found 78 modules in the proof of `exact_law` and 83 in the combined proof, excluding mathlib and the Lean distribution. The 78-module set contains no import of `Certificate`. The combined replay checks both declarations. The optional shorter command is documented for users who want to exclude the numerical verification. This local check did not test a second machine or an independent implementation of the Lean kernel.

## Axiom audit

All 46 reports from the final project replay are shown below with line wrapping normalized. The only axioms for the exact result are propositional extensionality, classical choice and quotient soundness. The numerical proof additionally uses `checked17._native.native_decide.ax_1_1` for the finite integer comparisons, so it trusts Lean's native compilation and runtime.

There is no `sorryAx` in the reports. A separate source check excluding comments found no `sorry`, `admit` or custom `axiom` declarations in the 83 Lean files. Some unmodified upstream comments describe earlier incomplete versions. The final axiom reports agree with the development builds for the main theorems.

```text
'Syracuse.extremal_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.extremal_scale_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.variation_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.flux_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.stop_to_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.flux_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.spacing_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.series_density_of_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'TaoCollatz.fine_scale_mixing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.finite_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.moment_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.RenewalPair.finite_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.power_from_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.Peak.separated' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.Peak.half_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.checked17' depends on axioms: [propext, Classical.choice, Quot.sound, checked17._native.native_decide.ax_1_1]
'Syracuse.Peak.peak_tilt_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.Peak.quiet_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.exactMoments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.exactCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.concrete_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.Peak.peak_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.series_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.cylinder_eq_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.critical_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.energy_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.integrable_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.Peak.weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.Peak.block_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.from_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.version_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.coefficient_of_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.Peak.uniform_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.analytic_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound, checked17._native.native_decide.ax_1_1]
'Syracuse.any_density' depends on axioms: [propext, Classical.choice, Quot.sound, checked17._native.native_decide.ax_1_1]
'Syracuse.if_convergent' depends on axioms: [propext, Classical.choice, Quot.sound, checked17._native.native_decide.ax_1_1]
'Syracuse.energy_step_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.any_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.bounded_increments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.finite_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.coefficient_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.tail_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.exact_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'Syracuse.exact_certified' depends on axioms: [propext, Classical.choice, Quot.sound, checked17._native.native_decide.ax_1_1]
```

## Scope of the number

The independent interval calculation and the finite certificate are unchanged from the earlier numerical package. The interval [0.547590675, 0.547590704] concerns an optimized lower-bound expression. It is not a two-sided enclosure of the actual coefficient. The proved statement is the strict inequality $\kappa>0.54759$.
