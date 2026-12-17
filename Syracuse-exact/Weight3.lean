import Haar3
import Cells

/-! The scaled measure and cylinder weights used to compare moments. -/

open MeasureTheory Finset
open scoped ENNReal

namespace Syracuse

/-- Haar measure scaled so that the set of units has mass one. -/
noncomputable def V : Measure Tri := (3/2 : ℝ≥0∞) • H

instance : IsFiniteMeasure V := by
  unfold V
  exact H.smul_finite (by finiteness)

noncomputable def mask (x : Tri) : ℝ :=
  if (red 2 (2*x)).val = 4 ∨ (red 2 (2*x)).val = 7 then 1 else 0

private def residue (n i : ℕ) : Set Tri := {x | (red n x).val = i}

private theorem residue_meas (n i : ℕ) : MeasurableSet (residue n i) :=
  (red_meas n) (Set.to_countable {j : ZMod (3^n) | j.val = i}).measurableSet

private theorem residue_mass (n i : ℕ) (hi : i < 3^n) :
    V.real (residue n i) = 3/2 * ((3 : ℝ)^n)⁻¹ := by
  have e : residue n i = {x | red n x = (i : ZMod (3^n))} := by
    ext x
    change (red n x).val = i ↔ red n x = ↑i
    constructor
    · intro hx
      rw [← hx, ZMod.natCast_zmod_val]
    · intro hx
      rw [hx, ZMod.val_natCast_of_lt hi]
  rw [e, V, measureReal_ennreal_smul_apply, measureReal_def, red_mass]
  norm_num

/-- Positive superlevel sets have mass at most one when the function
vanishes almost everywhere on the multiples of three. -/
theorem unit_cap {r : Tri → ℝ} (support : ∀ᵐ x ∂H, (red 1 x).val = 0 → r x = 0)
    (t : ℝ) (ht : 0 < t) : V {x | t < r x} ≤ 1 := by
  have h : V {x | t < r x} ≤ V (residue 1 0)ᶜ := by
    apply measure_mono_ae
    filter_upwards [Measure.ae_smul_measure support (3/2 : ℝ≥0∞)] with x hx
    intro hx' hz
    exact (ht.trans hx').ne' (hx hz)
  apply h.trans
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp
  rw [← measureReal_def, measureReal_compl (residue_meas 1 0),
    residue_mass 1 0 (by decide), V, measureReal_ennreal_smul_apply]
  norm_num

private def marked : Set Tri := residue 2 4 ∪ residue 2 7

private theorem marked_meas : MeasurableSet marked :=
  (residue_meas 2 4).union (residue_meas 2 7)

private theorem mask_eq :
    mask = ((fun x : Tri => 2*x) ⁻¹' marked).indicator (1 : Tri → ℝ) := by
  ext x
  simp [mask, Set.indicator, marked, residue]

theorem mask_i : Integrable mask V := by
  rw [mask_eq]
  exact (integrable_const (1 : ℝ)).indicator (double_mp.measurable marked_meas)

theorem mask_mass : (∫ x, mask x ∂V) ≤ 1/3 := by
  have d : V.map (fun x : Tri => 2*x) = V := by
    rw [V, Measure.map_smul _ double_mp.measurable.aemeasurable, double_mp.map_eq]
  rw [mask_eq, integral_indicator_one (double_mp.measurable marked_meas),
    ← map_measureReal_apply double_mp.measurable marked_meas, d]
  refine (measureReal_union_le (μ := V) (residue 2 4) (residue 2 7)).trans ?_
  rw [residue_mass 2 4 (by decide), residue_mass 2 7 (by decide)]
  norm_num

/-- For each residue class the weight is the indicator multiplied by the
number of unit classes. The formula also applies on nonunit classes. -/
private noncomputable def cellsAt (m : ℕ) (A : Means) (r : Tri → ℝ)
    (hr : Integrable r H)
    (h : ∀ i : ℕ, i < 3^(m+1) → (2:ℝ)*3^m * (3/2 *
      (∫ x in {x : Tri | (red (m+1) x).val = i}, r x ∂H)) = A.R m i) :
    Cells V r A m := by
  let N : ℝ := 2 * 3^m
  let W := fun i => (residue (m+1) i).indicator (fun _ => N)
  have prod (i : ℕ) : (fun x => W i x * r x) =
      (residue (m+1) i).indicator (fun x => N * r x) := by
    funext x
    exact (Set.indicator_mul_left _ (fun _ => N) r).symm
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    by_cases hx : x ∈ residue (m+1) i
    · rw [show W i x = N from Set.indicator_of_mem hx _]
      unfold N
      positivity
    · exact le_of_eq (Set.indicator_of_notMem hx _).symm
  · intro i hi
    dsimp only [W, N]
    rw [integral_indicator_const _ (residue_meas _ _), smul_eq_mul,
      residue_mass (m+1) i (mem_range.mp hi), pow_succ]
    apply le_of_eq
    field_simp
  · intro x
    have hi : (red (m+1) x).val ∈ range (width m) := mem_range.mpr (ZMod.val_lt _)
    rw [sum_eq_single_of_mem _ hi]
    · exact le_of_eq (Set.indicator_of_mem (show x ∈ residue (m+1) (red (m+1) x).val from rfl) _)
    · intro j _ hj
      exact Set.indicator_of_notMem (show x ∉ residue (m+1) j from Ne.symm hj) _
  · intro i hi
    rw [prod, V, integral_smul_measure, integral_indicator (residue_meas _ _),
      integral_const_mul, smul_eq_mul, show (3/2 : ℝ≥0∞).toReal = 3/2 by norm_num,
      mul_left_comm]
    exact h i (mem_range.mp hi)
  · intro i _
    exact (integrable_const N).indicator (residue_meas _ _)
  · intro i _
    rw [prod]
    exact ((hr.const_mul N).indicator (residue_meas _ _)).smul_measure (by finiteness)

/-- Specialization to the level used in the finite certificate. -/
noncomputable def makeCells (A : Means) (r : Tri → ℝ) (hr : Integrable r H)
    (h : ∀ i : ℕ, i < 3^17 → (2:ℝ)*3^16 * (3/2 *
      (∫ x in {x : Tri | (red 17 x).val = i}, r x ∂H)) = A.R 16 i) :
    Cells V r A 16 :=
  cellsAt 16 A r hr h

end Syracuse
