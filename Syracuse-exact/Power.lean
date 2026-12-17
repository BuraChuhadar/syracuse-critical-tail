import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Syracuse

/- With s = (x - y)² and p = xy, the two sides below are (x⁵ + y⁵)⁸
   and (x⁸ + y⁸ + c(xy)⁴)⁵. The difference has nonnegative coefficients
   in s and p, so the same certificate works on either side of x = y. -/
set_option maxHeartbeats 2000000 in
private theorem cross_coefficients (s p : ℝ) (hs : 0 ≤ s) (hp : 0 ≤ p) :
    (s^5 + 10*s^4*p + 35*s^3*p^2 + 50*s^2*p^3 + 25*s*p^4 + 4*p^5)^4 ≤
    (s^4 + 8*s^3*p + 20*s^2*p^2 + 16*s*p^3 + 2*p^4 +
      (10314331331/10000000000 : ℝ)*p^4)^5 := by
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem cross_poly (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^5 + y^5)^8 ≤
      (x^8 + y^8 + (10314331331/10000000000 : ℝ)*(x*y)^4)^5 := by
  have h := cross_coefficients ((x-y)^2) (x*y) (sq_nonneg _) (mul_nonneg hx hy)
  have h₁ : (x^5 + y^5)^2 = ((x-y)^2)^5 + 10*((x-y)^2)^4*(x*y) +
      35*((x-y)^2)^3*(x*y)^2 + 50*((x-y)^2)^2*(x*y)^3 +
      25*(x-y)^2*(x*y)^4 + 4*(x*y)^5 := by ring
  have h₂ : x^8 + y^8 = ((x-y)^2)^4 + 8*((x-y)^2)^3*(x*y) +
      20*((x-y)^2)^2*(x*y)^2 + 16*(x-y)^2*(x*y)^3 + 2*(x*y)^4 := by ring
  rw [← h₁, ← h₂, ← pow_mul] at h
  exact h

/-- Upper bound for the mixed part of the power of a nonnegative sum. -/
theorem cross_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b) ^ (8/5 : ℝ) - a ^ (8/5 : ℝ) - b ^ (8/5 : ℝ) ≤
      (10314331331/10000000000 : ℝ) * (a*b) ^ (4/5 : ℝ) := by
  have root (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
      (x ^ (1/5 : ℝ)) ^ n = x ^ ((n : ℝ)/5) := by
    rw [← Real.rpow_mul_natCast hx]
    congr 1
    ring
  have h := cross_poly (a ^ (1/5 : ℝ)) (b ^ (1/5 : ℝ))
    (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  rw [root a ha 5, root b hb 5, root a ha 8, root b hb 8,
    ← Real.mul_rpow ha hb, root _ (mul_nonneg ha hb) 4] at h
  norm_num at h
  rw [sub_sub, sub_le_iff_le_add']
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (add_nonneg ha hb)]
  norm_num
  exact h

end Syracuse
