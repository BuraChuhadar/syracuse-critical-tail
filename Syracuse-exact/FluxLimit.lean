import Flux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology

namespace Syracuse

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}

/-- The mean excess is decreasing, so the scaled excess is measurable. -/
theorem stop_measurable (iX : Integrable X μ) : Measurable (stop μ X) := by
  have h : Antitone (fun t : ℝ => ∫ z, max (X z - t) 0 ∂μ) := by
    intro a b hab
    refine integral_mono (iX.sub' (integrable_const b)).pos_part
      (iX.sub' (integrable_const a)).pos_part ?_
    exact fun z => max_le_max (sub_le_sub_left hab (X z)) le_rfl
  exact measurable_id.mul h.measurable

private lemma scaled_flux (iX : Integrable X μ) (hX : ∀ᵐ z ∂μ, 0 ≤ X z)
    {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) :
    (∫ z, cap (b*t) (X z) ∂μ) - (∫ z, cap (a*t) (X z) ∂μ) =
      2 * ∫ c in Set.Ioc a b, stop μ X (c*t) / c := by
  have h := mul_le_mul_of_nonneg_right hab ht.le
  rw [flux_identity iX hX (mul_pos ha ht) h, ← intervalIntegral.integral_of_le h,
    ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.smul_integral_comp_mul_right (fun s => stop μ X s / s) t,
    smul_eq_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro c hc
  rw [Set.uIcc_of_le hab] at hc
  have hc0 := ha.trans_le hc.1
  change t * (stop μ X (c*t) / (c*t)) = stop μ X (c*t) / c
  field_simp

/-- If a bounded scaled excess tends to a common limit along every fixed
rescaling of a sequence, cap increments along that sequence have a logarithmic limit. -/
theorem flux_limit {x : ℕ → ℝ} {L C : ℝ} (iX : Integrable X μ)
    (hX : ∀ᵐ z ∂μ, 0 ≤ X z) (tx : Tendsto x atTop atTop)
    (hu : ∀ t : ℝ, 0 < t → |stop μ X t| ≤ C)
    (hs : ∀ c : ℝ, 0 < c → Tendsto (fun n => stop μ X (c*x n)) atTop (𝓝 L))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n => (∫ z, cap (b*x n) (X z) ∂μ) - (∫ z, cap (a*x n) (X z) ∂μ))
      atTop (𝓝 (2*L*Real.log (b/a))) := by
  have hx := tx.eventually (eventually_gt_atTop (0 : ℝ))
  have hC : 0 ≤ C := (abs_nonneg _).trans (hu 1 one_pos)
  have hlim : Tendsto (fun n => ∫ c in Set.Ioc a b, stop μ X (c*x n) / c) atTop
      (𝓝 (∫ c in Set.Ioc a b, L / c)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · filter_upwards with n
      exact (((stop_measurable iX).comp (measurable_id.mul_const (x n))).div
        measurable_id).aestronglyMeasurable
    · refine ⟨C/a, ?_⟩
      filter_upwards [hx] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with c hc
      have hc0 : 0 < c := ha.trans hc.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hc0]
      exact (div_le_div_of_nonneg_right (hu _ (mul_pos hc0 hn)) hc0.le).trans
        (div_le_div_of_nonneg_left hC ha hc.1.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with c hc
      exact (hs c (ha.trans hc.1)).div_const c
  have heq : (∫ c in Set.Ioc a b, L / c) = L * Real.log (b/a) := by
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha (ha.trans_le hab), div_eq_mul_inv]
  rw [heq] at hlim
  rw [mul_assoc]
  apply (hlim.const_mul 2).congr'
  filter_upwards [hx] with n hn
  exact (scaled_flux iX hX ha hab hn).symm

#print axioms flux_limit

end Syracuse
