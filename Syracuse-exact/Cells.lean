import Projection
import Integral

open Finset MeasureTheory
namespace Syracuse

private lemma tangent8 (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    8 * a^(3/5:ℝ) * x - 3 * a^(8/5:ℝ) ≤ 5 * x^(8/5:ℝ) := by
  have poly (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
      8 * u^3 * t^5 - 3 * u^8 ≤ 5 * t^8 := by
    apply sub_nonneg.mp
    rw [show 5*t^8 - (8*u^3*t^5-3*u^8) = (t-u)^2 *
      (5*t^6+10*t^5*u+15*t^4*u^2+12*t^3*u^3+9*t^2*u^4+6*t*u^5+3*u^6) by ring]
    positivity
  have h := poly (x^(1/5:ℝ)) (a^(1/5:ℝ)) (by positivity) (by positivity)
  rw [← Real.rpow_mul_natCast ha, ← Real.rpow_mul_natCast hx,
    ← Real.rpow_mul_natCast ha, ← Real.rpow_mul_natCast hx] at h
  norm_num at h
  exact sub_le_iff_le_add.mpr h

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a unit class W is the number of unit classes times its indicator.
    Other indices are padded by zero. -/
structure Cells (ν : Measure Ω) (r : Ω → ℝ) (A : Means) (m : ℕ) where
  W : ℕ → Ω → ℝ
  pos : ∀ i x, 0 ≤ W i x
  mass : ∀ i ∈ range (width m), (∫ x, W i x ∂ν) ≤ 1
  cap : ∀ x, (∑ i ∈ range (width m), W i x) ≤ (2:ℝ)*3^m
  mean : ∀ i ∈ range (width m), (∫ x, W i x*r x ∂ν) = A.R m i
  iW : ∀ i ∈ range (width m), Integrable (W i) ν
  iWr : ∀ i ∈ range (width m), Integrable (fun x => W i x * r x) ν

theorem moment_lower {ν : Measure Ω} {r : Ω → ℝ} (A : Means) (m : ℕ)
    (C : Cells ν r A m) (pass : passes m = true)
    (hr : ∀ᵐ x ∂ν, 0 ≤ r x) (ir : Integrable (fun x => r x^(8/5:ℝ)) ν) :
    2241492/1000000 ≤ ∫ x, r x^(8/5:ℝ) ∂ν := by
  let J := range (width m)
  let g := fun i x => 8 * A.R m i^(3/5:ℝ) * (C.W i x * r x) -
    3 * A.R m i^(8/5:ℝ) * C.W i x
  have gi : ∀ i ∈ J, Integrable (g i) ν :=
    fun i hi => ((C.iWr i hi).const_mul _).sub' ((C.iW i hi).const_mul _)
  have cell (i : ℕ) (hi : i ∈ J) :
      5 * A.R m i^(8/5:ℝ) ≤ ∫ x, g i x ∂ν := by
    have ha := A.nonneg m i (mem_range.mp hi)
    dsimp only [g]
    rw [integral_sub ((C.iWr i hi).const_mul _) ((C.iW i hi).const_mul _),
        integral_const_mul, integral_const_mul, C.mean i hi]
    have he : A.R m i^(3/5:ℝ) * A.R m i = A.R m i^(8/5:ℝ) := by
      rw [← Real.rpow_add_one' ha (by norm_num)]
      norm_num
    have lt := mul_le_mul_of_nonneg_left (C.mass i hi)
      (show 0 ≤ 3 * A.R m i^(8/5:ℝ) by positivity)
    linarith
  have bound : (∫ x, ∑ i ∈ J, g i x ∂ν) ≤
      ∫ x, (5 * (2 * 3^m:ℝ)) * r x ^ (8/5:ℝ) ∂ν := by
    apply integral_mono_ae (integrable_finsetSum J gi) (ir.const_mul _)
    filter_upwards [hr] with x hx
    calc
      ∑ i ∈ J, g i x ≤ ∑ i ∈ J, C.W i x * (5*r x^(8/5:ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        dsimp only [g]
        have ht := mul_le_mul_of_nonneg_left
          (tangent8 _ _ hx (A.nonneg m i (mem_range.mp hi))) (C.pos i x)
        linarith
      _ ≤ (5 * (2 * 3^m:ℝ)) * r x^(8/5:ℝ) := by
        rw [← sum_mul]
        have h := mul_le_mul_of_nonneg_right (C.cap x)
          (show 0 ≤ 5*r x^(8/5:ℝ) by positivity)
        dsimp only [J]
        linarith
  rw [integral_finsetSum J gi, integral_const_mul] at bound
  have h := sum_le_sum cell
  rw [← mul_sum] at h
  have total := projection_lower A m pass
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 * 3^m by positivity)
  dsimp only [J] at h bound
  linarith only [h,bound,total]

end Syracuse

