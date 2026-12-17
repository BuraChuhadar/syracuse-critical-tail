import Effects3
import Extrema
import FluxLimit

open MeasureTheory Filter Topology
namespace Syracuse

lemma drift_pos : 0 < 3 * Real.log 3 - 4 * Real.log 2 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2^4) (by norm_num : (2:ℝ)^4 < 3^3)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  exact sub_pos.mpr h

namespace RenewalPair
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X F B : Ω → ℝ} (P : RenewalPair μ X F B)
include P

theorem identify_limit (hi : Integrable (fun x => F x * B x) μ)
    {x : ℕ → ℝ} {L : ℝ} (tx : Tendsto x atTop atTop)
    (hs : ∀ c : ℝ, 0 < c → Tendsto (fun n => stop μ X (c*x n)) atTop (𝓝 L)) :
    L = 4 * (∫ z, F z * B z ∂μ) / (3 * Real.log 3 - 4 * Real.log 2) := by
  have p := flux_limit P.ix P.nn tx (P.stop_bound hi) hs
    (by norm_num : (0:ℝ) < 2/3) (by norm_num : (2:ℝ)/3 ≤ 1)
  have q := flux_limit P.ix P.nn tx (P.stop_bound hi) hs
    (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) ≤ 2)
  have lim := (p.const_mul (3/4:ℝ)).sub (q.const_mul (1/4:ℝ))
  have z : Tendsto (fun n => ∫ y, gain (x n) (F y) (B y) ∂μ) atTop
      (𝓝 (3/4 * (2*L*Real.log (1/(2/3))) - 1/4 * (2*L*Real.log (2/1)))) := by
    apply lim.congr'
    filter_upwards [tx.eventually (eventually_ge_atTop 0)] with n hn
    rw [P.flux_formula hn, one_mul]
    unfold cap cut
    ring
  have e := tendsto_nhds_unique z ((P.gain_limit hi).comp tx)
  rw [show (1:ℝ)/(2/3) = 3/2 by norm_num, Real.log_div (by norm_num) (by norm_num), div_one] at e
  apply (eq_div_iff drift_pos.ne').mpr
  linarith

/-- Two-branch renewal, proved directly from the flux at extremal scales. -/
theorem finite_tail (hi : Integrable (fun x => F x * B x) μ) :
    Tendsto (fun t : ℝ => t^2 * μ.real {x | t < X x}) atTop
      (𝓝 (4 * (∫ z, F z * B z ∂μ) / (3 * Real.log 3 - 4 * Real.log 2))) := by
  let u := stop μ X
  have hb : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨48 * ∫ x, F x * B x ∂μ, ?_⟩
    change ∀ᶠ t in atTop, u t ≤ _
    filter_upwards [eventually_gt_atTop 0] with t ht using (le_abs_self _).trans (P.stop_bound hi t ht)
  have hl : IsBoundedUnder (· ≥ ·) atTop u := by
    refine ⟨0, ?_⟩
    change ∀ᶠ t in atTop, 0 ≤ u t
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_nonneg ht.le (integral_nonneg fun _ => le_max_right _ _)
  apply stop_to_tail P.ix
  apply tendsto_of_liminf_eq_limsup (u := u) _ _ hb hl
  · obtain ⟨x,h,tx⟩ := exists_seq_tendsto_liminf (u := u) (IsBounded.isCobounded_ge hb) hl
    apply P.identify_limit hi tx
    apply extremal_scale_low u _ x tx h _ P.scale_mono (P.harmonic hi)
    intro ε hε
    exact (eventually_lt_of_lt_liminf (sub_lt_self _ hε) hl).mono fun _ hx => hx.le
  · obtain ⟨x,h,tx⟩ := exists_seq_tendsto_limsup (u := u) (IsBounded.isCobounded_le hl) hb
    apply P.identify_limit hi tx
    apply extremal_scale u _ x tx h _ P.scale_mono (P.harmonic hi)
    intro ε hε
    exact (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hb).mono fun _ hx => hx.le

#print axioms finite_tail
end RenewalPair
end Syracuse
