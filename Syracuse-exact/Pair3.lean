import Kernel3
import Flux
open MeasureTheory Filter Topology Set
namespace Syracuse

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X F B : Ω → ℝ}

/-- Distributional form of the two inverse branches, with no independence assumption. -/
structure RenewalPair (μ : Measure Ω) (X F B : Ω → ℝ) : Prop where
  ix : Integrable X μ
  af : Measurable F
  ab : Measurable B
  ae_eq : ∀ᵐ x ∂μ, 0 ≤ F x ∧ 0 ≤ B x ∧ X x = F x + B x
  left : ∀ g : ℝ → ℝ, Measurable g → g 0 = 0 →
    (∫ x, g (F x) ∂μ) = (1/3:ℝ) * ∫ x, g (3/2 * X x) ∂μ
  right : ∀ g : ℝ → ℝ, Measurable g →
    (∫ x, g (B x) ∂μ) = ∫ x, g (1/2 * X x) ∂μ

namespace RenewalPair
variable (P : RenewalPair μ X F B)
include P

lemma nn : ∀ᵐ x ∂μ, 0 ≤ X x := by
  filter_upwards [P.ae_eq] with x h
  exact h.2.2.symm ▸ add_nonneg h.1 h.2.1

lemma int_f : Integrable F μ := by
  refine P.ix.mono' P.af.aestronglyMeasurable ?_
  filter_upwards [P.ae_eq] with x h
  rw [Real.norm_of_nonneg h.1, h.2.2]
  exact le_add_of_nonneg_right h.2.1

lemma int_b : Integrable B μ := by
  refine P.ix.mono' P.ab.aestronglyMeasurable ?_
  filter_upwards [P.ae_eq] with x h
  rw [Real.norm_of_nonneg h.2.1, h.2.2]
  exact le_add_of_nonneg_left h.1

lemma igain {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => gain t (F x) (B x)) μ := by
  have h := (cut_integrable P.ix P.nn ht).sub'
    (cut_integrable P.int_f (P.ae_eq.mono fun _ h => h.1) ht)
  refine (h.sub' (cut_integrable P.int_b (P.ae_eq.mono fun _ h => h.2.1) ht)).congr ?_
  filter_upwards [P.ae_eq] with x h
  simp only [h.2.2,gain]

lemma flux_formula {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, gain t (F x) (B x) ∂μ) =
    (∫ x, cut t (X x) ∂μ) - 3/4 * (∫ x, cut (2/3*t) (X x) ∂μ)
      - 1/4 * (∫ x, cut (2*t) (X x) ∂μ) := by
  have h : (fun x => gain t (F x) (B x)) =ᵐ[μ]
      (fun x => cut t (X x) - cut t (F x) - cut t (B x)) := by
    filter_upwards [P.ae_eq] with x hx
    rw [hx.2.2, gain]
  have fi := cut_integrable P.int_f (P.ae_eq.mono fun _ h => h.1) ht
  have bi := cut_integrable P.int_b (P.ae_eq.mono fun _ h => h.2.1) ht
  have xi := cut_integrable P.ix P.nn ht
  have mc : Measurable (cut t) := by unfold cut; fun_prop
  have f (y : ℝ) : cut t (3/2*y) = 9/4 * cut (2/3*t) y := by
    unfold cut
    rw [show 3/2*y-t = 3/2*(y-2/3*t) by ring, ← show (3/2:ℝ) * max (y-2/3*t) 0 = max (3/2*(y-2/3*t)) 0 by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/2),mul_zero]]
    ring
  have b (y : ℝ) : cut t (1/2*y) = 1/4 * cut (2*t) y := by
    unfold cut
    rw [show 1/2*y-t = 1/2*(y-2*t) by ring, ← show (1/2:ℝ) * max (y-2*t) 0 = max (1/2*(y-2*t)) 0 by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),mul_zero]]
    ring
  rw [integral_congr_ae h, integral_sub (xi.sub' fi) bi, integral_sub xi fi,
    P.left (cut t) mc (by simp [cut, max_eq_right (neg_nonpos.mpr ht)]), P.right (cut t) mc]
  simp_rw [f, b, integral_const_mul]
  ring

lemma iwindow {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x => window t (X x)) μ := by
  exact ((cut_integrable P.ix P.nn ht).sub'
    ((cut_integrable P.ix P.nn (by positivity : 0 ≤ 2/3*t)).const_mul (3/4:ℝ))).sub'
    ((cut_integrable P.ix P.nn (by positivity : 0 ≤ 2*t)).const_mul (1/4:ℝ))

lemma window_eq {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, window t (X x) ∂μ) = ∫ x, gain t (F x) (B x) ∂μ := by
  have i := cut_integrable P.ix P.nn ht
  have j := (cut_integrable P.ix P.nn (by positivity : 0 ≤ 2/3*t)).const_mul (3/4:ℝ)
  have k := (cut_integrable P.ix P.nn (by positivity : 0 ≤ 2*t)).const_mul (1/4:ℝ)
  unfold window
  rw [integral_sub (i.sub' j) k, integral_sub i j, integral_const_mul, integral_const_mul,
    P.flux_formula ht]

lemma lift_eq [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    4 * (∫ x, liftGain t (F x) (B x) ∂μ) =
      4 * stop μ X t - 3 * stop μ X (2/3*t) - stop μ X (2*t) := by
  let g := fun y : ℝ => max (y-t) 0
  have mg : Measurable g := by unfold g; fun_prop
  have h : (fun x => liftGain t (F x) (B x)) =ᵐ[μ]
      (fun x => t * (g (X x) - g (F x) - g (B x))) := by
    filter_upwards [P.ae_eq] with x hx
    rw [hx.2.2]; rfl
  have xi : Integrable (fun x => g (X x)) μ := (P.ix.sub' (integrable_const t)).pos_part
  have fi : Integrable (fun x => g (F x)) μ := (P.int_f.sub' (integrable_const t)).pos_part
  have bi : Integrable (fun x => g (B x)) μ := (P.int_b.sub' (integrable_const t)).pos_part
  have f (y : ℝ) : g (3/2*y) = 3/2 * max (y-2/3*t) 0 := by
    unfold g
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/2), mul_zero,
      show 3/2*y-t = 3/2*(y-2/3*t) by ring]
  have b (y : ℝ) : g (1/2*y) = 1/2 * max (y-2*t) 0 := by
    unfold g
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2), mul_zero,
      show 1/2*y-t = 1/2*(y-2*t) by ring]
  rw [integral_congr_ae h, integral_const_mul, integral_sub (xi.sub' fi) bi, integral_sub xi fi,
    P.left g mg (by simp [g, max_eq_right (neg_nonpos.mpr ht)]), P.right g mg]
  simp_rw [f, b, integral_const_mul]
  unfold stop g
  ring

end RenewalPair
end Syracuse
