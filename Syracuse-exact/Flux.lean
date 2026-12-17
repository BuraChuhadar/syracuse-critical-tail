import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Filter Topology

namespace Syracuse

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- The excess above a threshold, averaged and multiplied by the threshold. -/
noncomputable def stop (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  t * ∫ x, max (X x - t) 0 ∂μ

/-- A quadratic with linear growth beyond the threshold. -/
noncomputable def cap (t y : ℝ) : ℝ := y^2 - (max (y-t) 0)^2

/-- The cap is integrable under a first moment assumption. -/
theorem cap_integrable (iX : Integrable X μ) (hX : ∀ᵐ x ∂μ, 0 ≤ X x) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => cap t (X x)) μ := by
  apply (iX.const_mul (2*t)).mono'
  · have hc : Continuous (cap t) := by
      unfold cap
      fun_prop
    exact (hc.measurable.comp_aemeasurable iX.aemeasurable).aestronglyMeasurable
  filter_upwards [hX] with x hx
  rw [Real.norm_eq_abs, abs_le]
  unfold cap
  rcases le_total (X x) t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h hx]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h ht]

private lemma triangle_integral (t y : ℝ) :
    (∫ s in t..y, 2 * max (y-s) 0) = (max (y-t) 0)^2 := by
  rcases le_total t y with h | h
  · have hd : ∀ s ∈ Set.uIcc t y,
        HasDerivAt (fun z : ℝ => -(y-z)^2) (2 * max (y-s) 0) s := by
      intro s hs
      rw [Set.uIcc_of_le h] at hs
      rw [max_eq_left (sub_nonneg.mpr hs.2)]
      simpa using! (((hasDerivAt_id' s).const_sub y).pow 2).neg
    have hi : Continuous (fun s : ℝ => 2 * max (y-s) 0) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _),
      max_eq_left (sub_nonneg.mpr h)]
    ring
  · have hzero : (∫ s in t..y, 2 * max (y-s) 0) = ∫ _ in t..y, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_ge h] at hs
      change 2 * max (y-s) 0 = 0
      rw [max_eq_right (sub_nonpos.mpr hs.1), mul_zero]
    rw [hzero, max_eq_right (sub_nonpos.mpr h)]
    simp

private lemma cap_difference {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    cap b y - cap a y = ∫ s in Set.Ioc a b, 2 * max (y-s) 0 := by
  have hc : Continuous (fun s : ℝ => 2 * max (y-s) 0) := by fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a b (μ := volume)) (hc.intervalIntegrable b y)
  rw [triangle_integral b y, triangle_integral a y, intervalIntegral.integral_of_le hab] at h
  unfold cap
  linarith only [h]

variable [IsFiniteMeasure μ]

/-- Integrating the excess over the threshold recovers the cap increment.
No second moment of the random variable is needed. -/
theorem flux_identity (iX : Integrable X μ) (hX : ∀ᵐ x ∂μ, 0 ≤ X x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x, cap b (X x) ∂μ) - (∫ x, cap a (X x) ∂μ) =
      2 * ∫ s in Set.Ioc a b, stop μ X s / s := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioc a b)
  have hs : Integrable (fun s : ℝ => s) ν := continuous_id.integrableOn_Ioc
  have hi : Integrable (Function.uncurry (fun x s => 2 * max (X x - s) 0)) (μ.prod ν) :=
    ((iX.comp_fst ν).sub' (hs.comp_snd μ)).pos_part.const_mul 2
  rw [← integral_sub (cap_integrable iX hX (ha.le.trans hab)) (cap_integrable iX hX ha.le)]
  simp_rw [cap_difference hab]
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  have hp : 0 < s := ha.trans h.1
  rw [integral_const_mul, stop, mul_div_cancel_left₀ _ hp.ne']

/-- Secants of the mean excess control the tail at both endpoints. -/
private lemma excess_bounds (iX : Integrable X μ) {a b : ℝ} (hab : a ≤ b) :
    (b-a) * μ.real {x | b < X x} ≤
      (∫ x, max (X x-a) 0 ∂μ) - (∫ x, max (X x-b) 0 ∂μ) ∧
    (∫ x, max (X x-a) 0 ∂μ) - (∫ x, max (X x-b) 0 ∂μ) ≤
      (b-a) * μ.real {x | a < X x} := by
  have hm (t : ℝ) : NullMeasurableSet {x | t < X x} μ :=
    nullMeasurableSet_lt aemeasurable_const iX.aemeasurable
  have hi (t : ℝ) : Integrable (fun x => max (X x - t) 0) μ :=
    (iX.sub' (integrable_const t)).pos_part
  let I := fun t : ℝ => Set.indicator {x | t < X x} (fun _ => b-a)
  have iI (t : ℝ) : Integrable (I t) μ := (integrable_const _).indicator₀ (hm t)
  have eI (t : ℝ) : (∫ x, I t x ∂μ) = (b-a) * μ.real {x | t < X x} := by
    unfold I
    rw [integral_indicator₀ (hm t), setIntegral_const, smul_eq_mul, mul_comm]
  rw [← integral_sub (hi a) (hi b), ← eI b, ← eI a]
  constructor
  · refine integral_mono (iI b) ((hi a).sub' (hi b)) ?_
    intro x
    change I b x ≤ max (X x-a) 0 - max (X x-b) 0
    by_cases h : b < X x
    · rw [show I b x = b-a from Set.indicator_of_mem h _,
        max_eq_left (sub_nonneg.mpr (hab.trans h.le)), max_eq_left (sub_nonneg.mpr h.le)]
      linarith
    · rw [show I b x = 0 from Set.indicator_of_notMem h _]
      exact sub_nonneg.mpr (max_le_max (sub_le_sub_left hab _) le_rfl)
  · refine integral_mono ((hi a).sub' (hi b)) (iI a) ?_
    intro x
    change max (X x-a) 0 - max (X x-b) 0 ≤ I a x
    by_cases h : a < X x
    · rw [show I a x = b-a from Set.indicator_of_mem h _,
        max_eq_left (sub_nonneg.mpr h.le)]
      linarith only [le_max_left (X x-b) 0]
    · rw [show I a x = 0 from Set.indicator_of_notMem h _,
        max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
      exact sub_nonpos.mpr (le_max_right _ _)

private lemma enlarge_between {u v : ℝ} (h : u < v) : ∃ r : ℝ, 1 < r ∧ r*u < v := by
  have h1 : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  exact (h2.and ((h1.mul_const u).eventually (gt_mem_nhds (show 1*u < v by simpa using h)))).exists

/-- The scaled excess limit implies the same scaled tail limit.
For each ratio r greater than one the two secants give, in the limit,
a lower bound L/r and an upper bound r L. -/
theorem stop_to_tail (iX : Integrable X μ) {L : ℝ}
    (hL : Tendsto (stop μ X) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ => t^2 * μ.real {x | t < X x}) atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨r, hr, hur⟩ := enlarge_between hu
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hd := sub_pos.mpr hr
    have hrT : Tendsto (fun t : ℝ => r*t) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hr0).mpr tendsto_id
    have lim := (hL.const_mul r).sub (hL.comp hrT)
    have gap : (r*(r-1))*u < r*L - L := by
      linarith only [mul_lt_mul_of_pos_left hur hd]
    filter_upwards [lim.eventually (lt_mem_nhds gap), eventually_gt_atTop (0 : ℝ)] with t h ht
    change (r*(r-1))*u < r * stop μ X t - stop μ X (r*t) at h
    have hsec := (excess_bounds iX (le_mul_of_one_le_left ht.le hr.le)).2
    apply lt_of_mul_lt_mul_left _ (mul_nonneg hr0.le hd.le)
    refine h.trans_le ?_
    unfold stop
    linarith only [mul_le_mul_of_nonneg_left hsec (mul_nonneg hr0.le ht.le)]
  · intro v hv
    obtain ⟨r, hr, hrv⟩ := enlarge_between hv
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hd := sub_pos.mpr hr
    have hrT : Tendsto (fun t : ℝ => t/r) atTop atTop :=
      (tendsto_div_const_atTop_of_pos hr0).mpr tendsto_id
    have lim := ((hL.comp hrT).const_mul (r*r)).sub (hL.const_mul r)
    have gap : r*r*L - r*L < (r-1)*v := by
      linarith only [mul_lt_mul_of_pos_left hrv hd]
    filter_upwards [lim.eventually (gt_mem_nhds gap), eventually_gt_atTop (0 : ℝ)] with t h ht
    change r*r * stop μ X (t/r) - r * stop μ X t < (r-1)*v at h
    have hsec := (excess_bounds iX (div_le_self ht.le hr.le)).1
    apply lt_of_mul_lt_mul_left _ hd.le
    refine lt_of_le_of_lt ?_ h
    unfold stop
    have hh := mul_le_mul_of_nonneg_left hsec (mul_nonneg hr0.le ht.le)
    field_simp at hh ⊢
    linarith only [hh]

#print axioms flux_identity
#print axioms stop_to_tail

end Syracuse
