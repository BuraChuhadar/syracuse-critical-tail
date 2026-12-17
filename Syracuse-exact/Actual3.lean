import Model3
import Series3
import Iid3
import Unique3
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Filter Topology Set TaoCollatz
open scoped ENNReal
namespace Syracuse

/-- The *actual* pushforward on the 3-adic integers, before taking densities. -/
noncomputable def seriesLaw : Measure Tri := gaps3.map series3

instance : IsProbabilityMeasure seriesLaw := by
  constructor
  rw [seriesLaw, Measure.map_apply measSeries MeasurableSet.univ, preimage_univ, measure_univ]

theorem series_reduction (n : ℕ) : seriesLaw.map (red n) = (syracZ n).toMeasure := by
  rw [seriesLaw, Measure.map_map (red_meas n) measSeries]
  exact (congrArg (fun f => gaps3.map f) (funext (red_series n))).trans (offset3 n)

theorem series_class (n : ℕ) (j : ZMod (3^n)) :
    seriesLaw {x | red n x = j} = (syracZ n) j := by
  change seriesLaw (red n ⁻¹' {j}) = _
  rw [← Measure.map_apply (red_meas n) (measurableSet_singleton j), series_reduction,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem cylinder_eq_law (d : Tri → ℝ) (hd : SyracuseDensity d) :
    seriesLaw = H.withDensity (fun x => ENNReal.ofReal (d x)) := by
  have agree (n : ℕ) (j : ZMod (3^n)) : seriesLaw {x | red n x = j} =
      H.withDensity (fun x => ENNReal.ofReal (d x)) {x | red n x = j} := by
    have hs : MeasurableSet {x | red n x = j} := (red_meas n) (measurableSet_singleton j)
    rw [series_class, withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
      hd.1.restrict (ae_restrict_of_ae hd.2.1), hd.2.2 n j,
      ENNReal.ofReal_toReal ((syracZ n).apply_ne_top j)]
  apply ext_of_generate_finite cylinders cylinders_generate cylinders_pi
  · rintro s ⟨n,j,rfl⟩
    exact agree n j
  · have hu : {x | red 0 x = 0} = univ := by
      apply eq_univ_iff_forall.mpr
      intro x
      exact (ZMod.val_eq_zero (red 0 x)).mp (Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (ZMod.val_lt (red 0 x))))
    rw [← hu]
    exact agree 0 0

/-- A density in the usual measure-theoretic sense has all the same
    cylinder moments, hence is a.e. equal to any other version. -/
theorem density_of_law {d : Tri → ℝ} (hi : Integrable d H)
    (hn : ∀ᵐ x ∂H, 0 ≤ d x)
    (law : seriesLaw = H.withDensity (fun x => ENNReal.ofReal (d x))) : SyracuseDensity d := by
  refine ⟨hi,hn,fun n j => ?_⟩
  have hs : MeasurableSet {x | red n x = j} := (red_meas n) (measurableSet_singleton j)
  rw [← series_class, law, withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
    hi.restrict (ae_restrict_of_ae hn), ENNReal.toReal_ofReal
      (integral_nonneg_of_ae (ae_restrict_of_ae hn))]

#print axioms series_reduction
#print axioms cylinder_eq_law
end Syracuse

