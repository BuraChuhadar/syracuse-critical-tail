import Cells

/-!
An interface to the probability law.  The point of separating this file
from Certificate.lean is that the analytic implication is kernel-only.
All integrals here use normalized Haar measure on the units in the application.
-/
open MeasureTheory
namespace Syracuse
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The first branch, remaining branches, and the ordered off-diagonal
interaction of the geometric law. The function J is normalized to the units.
The doubling transformation is denoted by T. -/
structure Split (ν : Measure Ω) (r : Ω → ℝ) where
  f : Ω → ℝ
  b : Ω → ℝ
  w : Ω → ℝ
  T : Ω → Ω
  J : Ω → ℝ
  hf : ∀ᵐ x ∂ν, 0 ≤ f x
  hb : ∀ᵐ x ∂ν, 0 ≤ b x
  hr : ∀ᵐ x ∂ν, r x = f x + b x
  hw : ∀ᵐ x ∂ν, 0 ≤ w x
  hs : ∀ᵐ x ∂ν, f x ≠ 0 → 1 ≤ w x
  ir : Integrable (fun x => r x ^ (8/5 : ℝ)) ν
  iF : Integrable (fun x => f x ^ (8/5 : ℝ)) ν
  ib : Integrable (fun x => b x ^ (8/5 : ℝ)) ν
  iw : Integrable w ν
  iJ : Integrable J ν
  iJT : Integrable (fun x => J (T x)) ν
  ef : (∫ x, f x ^ (8/5 : ℝ) ∂ν) =
      (3/2 : ℝ)^(8/5 : ℝ)/3 * ∫ x, r x ^ (8/5 : ℝ) ∂ν
  eb : (∫ x, b x ^ (8/5 : ℝ) ∂ν) =
      (1/2 : ℝ)^(8/5 : ℝ) * ∫ x, r x ^ (8/5 : ℝ) ∂ν
  ew : (∫ x, w x ∂ν) ≤ 1/3
  shift : (∫ x, J (T x) ∂ν) = ∫ x, J x ∂ν
  interaction : ∀ᵐ x ∂ν, J x = 2 * (f x * b x) + (1/4) * J (T x)

/-- An ordered pair of distinct branches either involves the first branch,
    or both branch indices shift down by one under doubling. -/
theorem overlap {ν : Measure Ω} {r : Ω → ℝ} (S : Split ν r) :
    Integrable (fun x => S.f x * S.b x) ν ∧
    (∫ x, S.f x * S.b x ∂ν) = 3/8 * ∫ x, S.J x ∂ν := by
  have eq : (fun x => S.f x * S.b x) =ᵐ[ν]
      (fun x => (1/2:ℝ) * (S.J x - 1/4 * S.J (S.T x))) := by
    filter_upwards [S.interaction] with x hx
    linarith
  constructor
  · exact ((S.iJ.sub' (S.iJT.const_mul (1/4:ℝ))).const_mul (1/2:ℝ)).congr eq.symm
  · rw [integral_congr_ae eq, integral_const_mul,
      integral_sub S.iJ (S.iJT.const_mul (1/4:ℝ)), integral_const_mul, S.shift]
    ring

/-- The purely mathematical theorem, conditional on a check of the integer
    certificate and on the law and interaction inputs stated here.
    kappa is for full Haar; c = (2/3) * kappa is for unit Haar. -/
theorem reduction {ν : Measure Ω} {r : Ω → ℝ}
    (A : Means) (C : Cells ν r A 16) (S : Split ν r)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (renewal : (3/2) * (∫ x, S.J x ∂ν) =
        2 * (Real.log 3 - 4/3 * Real.log 2) * κ)
    (finiteCheck : passes 16 = true) :
    36506/100000 < (2/3)*κ ∧ 54759/100000 < κ := by
  have hr : ∀ᵐ x ∂ν, 0 ≤ r x := by
    filter_upwards [S.hf, S.hb, S.hr] with x hf hb hx
    rw [hx]
    exact add_nonneg hf hb
  have hm := moment_lower A 16 C finiteCheck hr S.ir
  obtain ⟨hi,he⟩ := overlap S
  have h := integral_bound ν r S.f S.b S.w (2/3*κ)
    S.hf S.hb S.hr S.hw S.hs S.ir S.iF S.ib hi S.iw S.ef S.eb S.ew hm (by positivity)
    (by linarith only [he,renewal])
  exact ⟨h, by linarith⟩

#print axioms reduction
end Syracuse

