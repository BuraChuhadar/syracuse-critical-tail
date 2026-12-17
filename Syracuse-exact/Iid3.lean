import Mathlib.Probability.ProductMeasure
import TaoCollatz.Syracuse.SyracRV

/-!
# An infinite source for all finite Syracuse offsets

The first `n` gaps of one product-distributed sequence have exactly the
finite iid law used by `syracZ n`. The offset map therefore gives the
prescribed law at every level on the same probability space.
-/

open MeasureTheory TaoCollatz

namespace Syracuse

/-- Independent geometric gaps, indexed from zero. -/
noncomputable def gaps3 : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => geomHalf.toMeasure)

instance : IsProbabilityMeasure gaps3 := by unfold gaps3; infer_instance

private theorem meas_prefix3 (n : ℕ) :
    Measurable (fun a : ℕ → ℕ => fun i : Fin n => a i.val) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

/-- Every prefix has the finite product PMF, including the empty prefix. -/
theorem prefix3 (n : ℕ) :
    gaps3.map (fun a => fun i : Fin n => a i.val) = (geomHalf.iid n).toMeasure := by
  apply Measure.ext_of_singleton
  intro v
  let b := fun i : ℕ => if hi : i < n then v ⟨i, hi⟩ else 0
  have h : (fun a : ℕ → ℕ => fun i : Fin n => a i.val) ⁻¹' {v} =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun i => {b i}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro ha i hi
      rw [show b i = v ⟨i, hi⟩ by simp [b, hi]]
      exact congrFun ha ⟨i, hi⟩
    · intro ha
      funext i
      simpa [b] using ha i.val i.isLt
  rw [Measure.map_apply (meas_prefix3 n) (measurableSet_singleton _), h, gaps3,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.iid_apply_eq_prod,
    ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [b]

/-- The offset of this sequence reduced modulo `3^n` has the Syracuse law. -/
theorem offset3 (n : ℕ) :
    gaps3.map (fun a => ∑ j ∈ Finset.range n,
      (3 : ZMod (3 ^ n)) ^ j * (2 : ZMod (3 ^ n))⁻¹ ^
        (∑ i ∈ Finset.range (j+1), a i)) = (syracZ n).toMeasure := by
  let g := fun v : Fin n → ℕ => ∑ j ∈ Finset.range n,
    (3 : ZMod (3 ^ n)) ^ j * (2 : ZMod (3 ^ n))⁻¹ ^ pre v (j+1)
  have mg : Measurable g := measurable_of_countable _
  change _ = ((geomHalf.iid n).map g).toMeasure
  rw [← PMF.toMeasure_map g _ mg, ← prefix3, Measure.map_map mg (meas_prefix3 n)]
  apply congrArg (fun F : (ℕ → ℕ) → ZMod (3^n) => gaps3.map F)
  funext a
  dsimp only [Function.comp_apply, g]
  apply Finset.sum_congr rfl
  intro j hj
  have hp : pre (fun i : Fin n => a i.val) (j+1) = ∑ i ∈ Finset.range (j+1), a i := by
    unfold pre
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi hj
    rw [dite_eq_left (show i < n by omega)]
  rw [hp]

end Syracuse
