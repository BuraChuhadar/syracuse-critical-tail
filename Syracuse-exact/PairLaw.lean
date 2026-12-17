import Pair3
import Fields3

open MeasureTheory
open scoped ENNReal

namespace Syracuse

noncomputable def front (x : Tri) := (3/2:ℝ) * B3 (2*x)
noncomputable def back (x : Tri) := (1/2:ℝ) * density3 (2*x)

private lemma haar_double_integral (g : Tri → ℝ) (mg : Measurable g) :
    (∫ x, g (2*x) ∂H) = ∫ x, g x ∂H := by
  rw [← integral_map double_mp.measurable.aemeasurable mg.aestronglyMeasurable,
    double_mp.map_eq]

/-- The first branch is supported on one residue class after doubling.
Transporting Haar measure along the shift accounts for the factor one third. -/
private lemma front_law (t : Converges3) (g : ℝ → ℝ) (mg : Measurable g) (hg : g 0 = 0) :
    (∫ x, g (front x) ∂H) = (1/3:ℝ) * ∫ x, g (3/2 * density3 x) ∂H := by
  let f : Tri → ℝ := fun x => g (3/2 * B3 x)
  have mf : Measurable f := mg.comp (measurable_const.mul measB)
  have hs : MeasurableSet {x | red 1 x = 1} := red_meas 1 (measurableSet_singleton _)
  have rest : (∫ x in {x | red 1 x = 1}, f x ∂H) = ∫ x, f x ∂H := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : red 1 x = 1
    · exact Set.indicator_of_mem h f
    · rw [Set.indicator_of_notMem (show x ∉ {x | red 1 x = 1} from h)]
      simp [f, b3_off x h, hg]
  have h := integral_map (show AEMeasurable (fun x : Tri => 3*x+1) H by fun_prop)
    mf.aestronglyMeasurable
  rw [shift_map, integral_smul_measure, smul_eq_mul, rest] at h
  norm_num only [ENNReal.toReal_ofNat] at h
  have hmap : (∫ x, f (3*x+1) ∂H) = ∫ x, g (3/2 * density3 x) ∂H := by
    apply integral_congr_ae
    filter_upwards [shifted t] with x hx
    simp only [f, hx, density3]
  change (∫ x, f (2*x) ∂H) = _
  rw [haar_double_integral f mf, ← hmap, ← h]
  ring

/-- The actual density on the 3-adic integers satisfies the two branch laws. -/
theorem concrete_pair (t : Converges3) (ix : Integrable density3 H) :
    RenewalPair H density3 front back := by
  refine ⟨ix, measurable_const.mul (measB.comp double_mp.measurable),
    measurable_const.mul (measDensity.comp double_mp.measurable), ?_, front_law t, ?_⟩
  · filter_upwards [two_branches t] with x h
    unfold front back density3
    refine ⟨mul_nonneg (by norm_num) h.1, ?_, ?_⟩
    · linarith only [h.2.1]
    · rw [h.2.2]
      ring
  · intro g mg
    exact haar_double_integral (fun x => g (1/2 * density3 x))
      (mg.comp (measurable_const.mul measDensity))

#print axioms concrete_pair

end Syracuse
