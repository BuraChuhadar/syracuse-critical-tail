import Power
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace Syracuse

/- The tangent line at z = q⁵. Substituting t = z^(1/5) gives a double root
   at t = q and a cubic with nonnegative coefficients. -/
private theorem tangent_four_fifths (z q : ℝ) (hz : 0 ≤ z) (hq : 0 ≤ q) :
    5*q*z^(4/5 : ℝ) ≤ 4*z + q^5 := by
  have poly (t : ℝ) (ht : 0 ≤ t) : 5*q*t^4 ≤ 4*t^5 + q^5 := by
    apply sub_nonneg.mp
    rw [show 4*t^5 + q^5 - 5*q*t^4 =
      (t-q)^2 * (4*t^3 + 3*q*t^2 + 2*q^2*t + q^3) by ring]
    positivity
  have h := poly (z ^ (1/5 : ℝ)) (Real.rpow_nonneg hz _)
  rw [← Real.rpow_mul_natCast hz, ← Real.rpow_mul_natCast hz] at h
  norm_num at h
  exact h

/- The constant term of the tangent is charged only on the support of f. -/
private theorem weighted_cross (f b w q : ℝ) (hf : 0 ≤ f) (hb : 0 ≤ b)
    (hw : 0 ≤ w) (hs : f ≠ 0 → 1 ≤ w) (hq : 0 ≤ q) :
    5*q*((f+b)^(8/5 : ℝ) - f^(8/5 : ℝ) - b^(8/5 : ℝ)) ≤
      (10314331331/10000000000 : ℝ) * (4*(f*b) + q^5*w) := by
  have bound : 5*q*(f*b)^(4/5 : ℝ) ≤ 4*(f*b) + q^5*w := by
    by_cases h : f = 0
    · rw [h, zero_mul, Real.zero_rpow (by norm_num : (4/5 : ℝ) ≠ 0),
        mul_zero, mul_zero, zero_add]
      positivity
    · exact (tangent_four_fifths _ _ (mul_nonneg hf hb) hq).trans
        (add_le_add_right (le_mul_of_one_le_right (by positivity) (hs h)) _)
  refine (mul_le_mul_of_nonneg_left (cross_bound f b hf hb) (by positivity : 0 ≤ 5*q)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

private theorem power_cap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^8 ≤ y^5) :
    x^(8/5 : ℝ) ≤ y := by
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) hy
  rw [← Real.rpow_mul_natCast hx]
  norm_num
  exact h

private theorem gap_lower :
    (324107718/10000000000 : ℝ) ≤
      1 - (3/2 : ℝ)^(8/5 : ℝ)/3 - (1/2 : ℝ)^(8/5 : ℝ) := by
  have h₁ := power_cap (3/2) (1913136751/1000000000)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := power_cap (1/2) (3298769777/10000000000)
    (by norm_num) (by norm_num) (by norm_num)
  linarith

private theorem drift_upper :
    Real.log 3 - (4/3)*Real.log 2 ≤ (174416049/1000000000 : ℝ) := by
  linarith only [Real.log_three_lt_d9, Real.log_two_gt_d9]

/- All rounding in these scalar estimates goes in the weaker direction.
   The final strict comparison uses only rational arithmetic. -/
private theorem scalar_bound (R M W c : ℝ) (eW : W ≤ 1/3) (eR : 2241492/1000000 ≤ R)
    (hc : 0 ≤ c) (eM : M ≤ (3/4)*(Real.log 3 - (4/3)*Real.log 2)*c)
    (h : 5*(678/1000 : ℝ) *
        (R - (3/2 : ℝ)^(8/5 : ℝ)/3 * R - (1/2 : ℝ)^(8/5 : ℝ) * R) ≤
        (10314331331/10000000000 : ℝ) * (4*M + (678/1000 : ℝ)^5 * W)) :
    36506/100000 < c := by
  have hR : 0 ≤ R := le_trans (by norm_num) eR
  have lower := mul_le_mul_of_nonneg_right gap_lower hR
  have upper := mul_le_mul_of_nonneg_right drift_upper hc
  linarith only [lower, upper, eW, eR, eM, h]

/-- Reduction from the split moments and mixed moment to a strict lower bound.
    The weight w can be the indicator of any measurable set supporting f.
    The measure itself need not have finite mass. -/
theorem integral_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (r f b w : Ω → ℝ) (c : ℝ)
    (hf : ∀ᵐ x ∂ν, 0 ≤ f x) (hb : ∀ᵐ x ∂ν, 0 ≤ b x)
    (hr : ∀ᵐ x ∂ν, r x = f x + b x)
    (hw : ∀ᵐ x ∂ν, 0 ≤ w x) (hs : ∀ᵐ x ∂ν, f x ≠ 0 → 1 ≤ w x)
    (ir : Integrable (fun x => r x ^ (8/5 : ℝ)) ν)
    (iF : Integrable (fun x => f x ^ (8/5 : ℝ)) ν)
    (ib : Integrable (fun x => b x ^ (8/5 : ℝ)) ν)
    (ifb : Integrable (fun x => f x * b x) ν)
    (iw : Integrable w ν)
    (ef : (∫ x, f x ^ (8/5 : ℝ) ∂ν) =
      (3/2 : ℝ)^(8/5 : ℝ)/3 * ∫ x, r x ^ (8/5 : ℝ) ∂ν)
    (eb : (∫ x, b x ^ (8/5 : ℝ) ∂ν) =
      (1/2 : ℝ)^(8/5 : ℝ) * ∫ x, r x ^ (8/5 : ℝ) ∂ν)
    (ew : (∫ x, w x ∂ν) ≤ 1/3)
    (er : 2241492/1000000 ≤ ∫ x, r x ^ (8/5 : ℝ) ∂ν)
    (hc : 0 ≤ c)
    (em : (∫ x, f x * b x ∂ν) ≤ (3/4)*(Real.log 3 - (4/3)*Real.log 2)*c) :
    36506/100000 < c := by
  have h :
      (∫ x, 5*(678/1000 : ℝ) *
        (r x ^ (8/5 : ℝ) - f x ^ (8/5 : ℝ) - b x ^ (8/5 : ℝ)) ∂ν) ≤
      ∫ x, (10314331331/10000000000 : ℝ) *
        (4*(f x*b x) + (678/1000 : ℝ)^5*w x) ∂ν := by
    refine integral_mono_ae (((ir.sub' iF).sub' ib).const_mul _)
      (((ifb.const_mul 4).add (iw.const_mul ((678/1000 : ℝ)^5))).const_mul _) ?_
    filter_upwards [hf, hb, hr, hw, hs] with x hfx hbx hrx hwx hsx
    rw [hrx]
    exact weighted_cross _ _ _ _ hfx hbx hwx hsx (by norm_num)
  rw [integral_const_mul, integral_sub (ir.sub' iF) ib, integral_sub ir iF,
    integral_const_mul, integral_add (ifb.const_mul 4) (iw.const_mul ((678/1000 : ℝ)^5)),
    integral_const_mul, integral_const_mul, ef, eb] at h
  exact scalar_bound _ _ _ c ew er hc em h

end Syracuse
