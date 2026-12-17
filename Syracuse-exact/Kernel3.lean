import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Filter Topology
namespace Syracuse

noncomputable def cut (t y : ℝ) := y^2 - (max (y-t) 0)^2
noncomputable def gain (t a b : ℝ) := cut t (a+b) - cut t a - cut t b
noncomputable def liftGain (t a b : ℝ) :=
  t * (max (a+b-t) 0 - max (a-t) 0 - max (b-t) 0)
noncomputable def window (t y : ℝ) :=
  cut t y - 3/4 * cut (2/3*t) y - 1/4 * cut (2*t) y

theorem gain_bounds {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ gain t a b ∧ gain t a b ≤ 2 * (a*b) ∧
    0 ≤ liftGain t a b ∧ liftGain t a b ≤ 2 * (a*b) := by
  unfold gain cut liftGain
  rcases le_total (a+b) t with e|e
  · rw [max_eq_right (show a+b-t ≤ 0 by linarith),
        max_eq_right (show a-t ≤ 0 by linarith), max_eq_right (show b-t ≤ 0 by linarith)]
    constructor <;> first | nlinarith | (refine ⟨?_,?_,?_⟩ <;> nlinarith)
  rw [max_eq_left (sub_nonneg.mpr e)]
  rcases le_total t a with h|h <;> rcases le_total t b with g|g
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr g)]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [mul_le_mul h g ht ha]
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr g)]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr g)]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr g)]
    have h1 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)
    have h2 := mul_le_mul (show a+b-t ≤ a by linarith) (show a+b-t ≤ b by linarith)
      (sub_nonneg.mpr e) ha
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg (a+b-t)]

theorem gain_done {t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b ≤ t) :
    gain t a b = 2 * (a*b) ∧ liftGain t a b = 0 := by
  unfold gain cut liftGain
  rw [max_eq_right (show a+b-t ≤ 0 by linarith),
      max_eq_right (show a-t ≤ 0 by linarith), max_eq_right (show b-t ≤ 0 by linarith)]
  constructor <;> ring

/-- The combined second difference has a positive kernel at the scale of the threshold. -/
theorem window_bounds {t y : ℝ} (ht : 0 ≤ t) :
    t * (max (y-t) 0 - max (y-2*t) 0) ≤ 12 * window t y ∧
      window t y ≤ t^2 / 3 ∧ (y ≤ 2/3*t → window t y = 0) := by
  unfold window cut
  rcases le_or_gt y (2/3*t) with a|a
  · rw [max_eq_right (show y-t ≤ 0 by linarith),
        max_eq_right (show y-2/3*t ≤ 0 by linarith), max_eq_right (show y-2*t ≤ 0 by linarith)]
    refine ⟨?_,?_,fun _ => ?_⟩ <;> nlinarith
  rw [max_eq_left (show 0 ≤ y-2/3*t by linarith)]
  refine ⟨?_,?_,fun h => (a.not_ge h).elim⟩
  · rcases le_total y t with b|b
    · rw [max_eq_right (sub_nonpos.mpr b), max_eq_right (show y-2*t ≤ 0 by linarith)]
      nlinarith [sq_nonneg (y-2/3*t)]
    rw [max_eq_left (sub_nonneg.mpr b)]
    rcases le_total y (2*t) with c|c
    · rw [max_eq_right (sub_nonpos.mpr c)]
      nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
    rw [max_eq_left (sub_nonneg.mpr c)]
    nlinarith
  · rcases le_total y t with b|b
    · rw [max_eq_right (sub_nonpos.mpr b), max_eq_right (show y-2*t ≤ 0 by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a.le)]
    rw [max_eq_left (sub_nonneg.mpr b)]
    rcases le_total y (2*t) with c|c
    · rw [max_eq_right (sub_nonpos.mpr c)]
      nlinarith [sq_nonneg (y-2*t)]
    rw [max_eq_left (sub_nonneg.mpr c)]
    nlinarith

theorem cut_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (ix : Integrable X μ) (hx : ∀ᵐ x ∂μ, 0 ≤ X x) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => cut t (X x)) μ := by
  apply (ix.const_mul (2*t)).mono'
  · unfold cut
    have := ix.aemeasurable
    exact (show AEMeasurable (fun x => X x ^ 2 - max (X x - t) 0 ^ 2) μ by fun_prop).aestronglyMeasurable
  filter_upwards [hx] with x h
  unfold cut
  rw [Real.norm_eq_abs, abs_le]
  rcases le_total (X x) t with a|a
  · rw [max_eq_right (sub_nonpos.mpr a)]
    constructor <;> nlinarith
  rw [max_eq_left (sub_nonneg.mpr a)]
  constructor <;> nlinarith

end Syracuse
