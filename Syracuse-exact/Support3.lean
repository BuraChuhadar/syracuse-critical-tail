import Endpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Syracuse
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {r : Ω → ℝ}

/-- Integrate a quadratic tail bound on the part above the cutoff. -/
private theorem upper_part {T c p : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hp : p < 2)
    (tail : ∀ t ≥ T, t^2 * ν.real {x | t < r x} ≤ c) :
    (∫⁻ t in Ioi T, ν {x | t < r x} * ENNReal.ofReal (t ^ (p-1))) ≤
      ENNReal.ofReal (c * (T^(p-2)/(2-p))) := by
  have ha : p-3 < -1 := by linarith
  have aux : (∫⁻ t in Ioi T, ENNReal.ofReal (t^(p-3))) =
      ENNReal.ofReal (T^(p-2)/(2-p)) := by
    have nn : 0 ≤ᵐ[volume.restrict (Ioi T)] fun t : ℝ => t^(p-3) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hT.trans ht).le _
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hT) nn,
      integral_Ioi_rpow_of_lt ha hT, show p-3+1 = p-2 by ring,
      neg_div, ← div_neg_eq_neg_div, neg_sub]
  rw [ENNReal.ofReal_mul hc, ← aux, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := hT.trans ht
  have h := tail t (le_of_lt ht)
  have u : ν.real {x | t < r x} ≤ c/t^2 := by
    rw [le_div_iff₀ (by positivity : 0 < t^2), mul_comm]
    exact h
  rw [← ofReal_measureReal (μ := ν) (s := {x | t < r x}),
    ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right u (Real.rpow_nonneg ht'.le _)).trans_eq ?_
  rw [show p-1 = p-3+2 by ring, Real.rpow_add ht', Real.rpow_two]
  field_simp

private theorem lower_part (ν : Measure Ω)
    (r : Ω → ℝ) (one : ∀ t : ℝ, 0 < t → ν {x | t < r x} ≤ 1) {T p : ℝ} (hT : 0 < T) (hp : 0 < p) :
    (∫⁻ t in Ioc 0 T, ν {x | t < r x} * ENNReal.ofReal (t ^ (p-1))) ≤
      ENNReal.ofReal (T^p/p) := by
  have a : -1 < p-1 := by linarith
  have i : IntervalIntegrable (fun t : ℝ => t^(p-1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' a
  have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] fun t : ℝ => t^(p-1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have e : (∫ t in Ioc 0 T, t^(p-1)) = T^p/p := by
    rw [← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl a)]
    simp [Real.zero_rpow hp.ne']
  rw [← e, ofReal_integral_eq_lintegral_ofReal i.1 nn]
  apply setLIntegral_mono' measurableSet_Ioc
  intro t ht
  exact mul_le_of_le_one_left' (one t ht.1)

/-- The layer-cake estimate from the manuscript. -/
theorem power_from_tail (hr : 0 ≤ᵐ[ν] r) (hm : AEMeasurable r ν)
    (one : ∀ t : ℝ, 0 < t → ν {x | t < r x} ≤ 1) {T c p : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (hp : 1 < p) (hp' : p < 2) (tail : ∀ t ≥ T, t^2 * ν.real {x | t < r x} ≤ c) :
    Integrable (fun x => r x ^ p) ν ∧ (∫ x, r x ^ p ∂ν) ≤ T^p + p*c*T^(p-2)/(2-p) := by
  have hp0 : 0 < p := by linarith
  have nn : 0 ≤ᵐ[ν] fun x => r x ^ p := by
    filter_upwards [hr] with x hx
    exact Real.rpow_nonneg hx p
  have a : 0 ≤ T^p / p := by positivity
  have b : 0 ≤ c * (T^(p-2)/(2-p)) :=
    mul_nonneg hc (div_nonneg (Real.rpow_nonneg hT.le _) (sub_nonneg.mpr hp'.le))
  have eq : T^p + p*c*T^(p-2)/(2-p) = p * (T^p/p + c*(T^(p-2)/(2-p))) := by
    rw [mul_add, mul_div_cancel₀ _ hp0.ne']
    ring
  have h : (∫⁻ x, ENNReal.ofReal (r x ^ p) ∂ν) ≤
      ENNReal.ofReal (T^p + p*c*T^(p-2)/(2-p)) := by
    rw [eq, lintegral_rpow_eq_lintegral_meas_lt_mul ν hr hm hp0,
      ENNReal.ofReal_mul hp0.le, ENNReal.ofReal_add a b,
      ← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    exact mul_le_mul_of_nonneg_left (add_le_add (lower_part ν r one hT hp0)
      (upper_part hT hc hp' tail)) bot_le
  have hi : Integrable (fun x => r x ^ p) ν :=
    ⟨(hm.pow_const p).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal nn).mpr
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi nn] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (by rw [eq]; exact mul_nonneg hp0.le (add_nonneg a b))).mp h⟩

#print axioms power_from_tail
end Syracuse

