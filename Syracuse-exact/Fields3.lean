import Branch3
import Weight3
import Support3

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Syracuse

noncomputable def R3 (x : Tri) := limsup (fun n => rN n x) atTop
noncomputable def B3 (x : Tri) := limsup (fun n => fN n x) atTop
noncomputable def density3 (x : Tri) := (3/2:ℝ) * R3 x

def Converges3 : Prop :=
  ∀ᵐ x ∂H, Tendsto (fun n => rN n x) atTop (𝓝 (R3 x))

theorem measR : Measurable R3 := by
  apply Measurable.limsup (f := rN)
  intro n
  exact (measurable_of_countable (fun i : ZMod (3^n) =>
      (2/3:ℝ) * ((3:ℝ)^n * mass3 n i.val))).comp (red_meas n)

theorem measB : Measurable B3 := by
  apply Measurable.limsup (f := fN)
  intro n
  exact (measurable_of_countable (fun i : ZMod (3^(n+1)) =>
    if i.val % 3 = 1 then (3:ℝ)^n * mass3 n (i.val / 3) else 0)).comp (red_meas _)

theorem measDensity : Measurable density3 := measurable_const.mul measR

theorem vInt (g : Tri → ℝ) : (∫ x, g x ∂V) = 3/2 * ∫ x, g x ∂H := by
  rw [V,integral_smul_measure,smul_eq_mul]
  norm_num

theorem double_int (g : Tri → ℝ) (mg : Measurable g) :
    (∫ x, g (2*x) ∂V) = ∫ x, g x ∂V := by
  rw [vInt, vInt g, ← integral_map double_mp.measurable.aemeasurable
    mg.aestronglyMeasurable, double_mp.map_eq]

theorem r3_nn (t : Converges3) : ∀ᵐ x ∂H, 0 ≤ R3 x := by
  filter_upwards [t] with x hx
  apply ge_of_tendsto hx
  exact Eventually.of_forall fun n => by unfold rN mass3; positivity

theorem r3_zero (x : Tri) (hx : (red 1 x).val = 0) : R3 x = 0 := by
  have t : Tendsto (fun n => rN n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact (rN_zero m x hx).symm
  exact t.limsup_eq

theorem b3_off (x : Tri) (hx : red 1 x ≠ 1) : B3 x = 0 := by
  unfold B3
  simp only [fN_off _ x hx,limsup_const]

theorem support_mask (x : Tri) (hx : B3 (2*x) ≠ 0) : 1 ≤ mask x := by
  unfold mask
  split
  · exact le_rfl
  · rename_i h
    apply False.elim
    apply hx
    have t : Tendsto (fun n => fN n (2*x)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      exact (fN_support m (2*x) (not_or.mp h)).symm
    exact t.limsup_eq

theorem shifted (t : Converges3) :
    ∀ᵐ x ∂H, B3 (3*x+1) = 3/2 * R3 x := by
  filter_upwards [t] with x hx
  unfold B3
  simp only [shiftN]
  exact ((tendsto_const_nhds (x := (3/2:ℝ))).mul hx).limsup_eq

set_option maxHeartbeats 1200000 in
theorem two_branches (t : Converges3) :
    ∀ᵐ x ∂H, 0 ≤ B3 (2*x) ∧ 0 ≤ 1/2 * R3 (2*x) ∧
      R3 x = B3 (2*x) + 1/2 * R3 (2*x) := by
  have ta : ∀ᵐ x ∂H, Tendsto (fun n => rN (n+1) x) atTop (𝓝 (R3 x)) :=
    by
      unfold Converges3 at t
      filter_upwards [t] with x hx
      exact hx.comp (tendsto_add_atTop_nat 1)
  have he : ∀ᵐ x ∂H, Tendsto (fun n => rN (n+1) (2*x)) atTop (𝓝 (R3 (2*x))) :=
    double_mp.quasiMeasurePreserving.ae ta
  filter_upwards [ta,he] with x hx hy
  have tf : Tendsto (fun n => fN n (2*x)) atTop (𝓝 (R3 x - 1/2 * R3 (2*x))) := by
    apply (hx.sub ((tendsto_const_nhds (x := (1/2:ℝ))).mul hy)).congr'
    filter_upwards with n
    exact sub_eq_of_eq_add (splitN n x)
  have nn : 0 ≤ R3 x - 1/2 * R3 (2*x) := by
    apply ge_of_tendsto tf
    exact Eventually.of_forall fun n => by unfold fN mass3; split <;> positivity
  have ny : 0 ≤ R3 (2*x) := by
    apply ge_of_tendsto hy
    exact Eventually.of_forall fun n => by unfold rN mass3; positivity
  have eb : B3 (2*x) = R3 x - 1/2 * R3 (2*x) := tf.limsup_eq
  rw [eb]
  exact ⟨nn, mul_nonneg (by norm_num) ny, (sub_add_cancel _ _).symm⟩

theorem first_moment (t : Converges3) (p : ℝ) (hp : 1 < p) :
    (∫ x, (B3 (2*x)) ^ p ∂V) = (3/2:ℝ)^p / 3 * ∫ x, R3 x ^ p ∂V := by
  let g := fun x => B3 x ^ p
  have mg : Measurable g := measB.pow_const _
  have hs : MeasurableSet {x | red 1 x = 1} := red_meas 1 (measurableSet_singleton _)
  have rest : (∫ x in {x | red 1 x = 1}, g x ∂H) = ∫ x, g x ∂H := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : red 1 x = 1
    · exact Set.indicator_of_mem h g
    · rw [Set.indicator_of_notMem (show x ∉ {x | red 1 x = 1} from h), show g x = 0 by
        simp [g,b3_off x h,Real.zero_rpow (by linarith : p ≠ 0)]]
  have e : (3:ℝ) * (∫ x, g x ∂H) = (3/2:ℝ)^p * ∫ x, R3 x ^ p ∂H := by
    have a := integral_map (show AEMeasurable (fun x : Tri => 3*x+1) H by fun_prop)
      (mg.aestronglyMeasurable)
    rw [shift_map, integral_smul_measure, smul_eq_mul, rest] at a
    norm_num only [ENNReal.toReal_ofNat] at a
    rw [a, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [shifted t,r3_nn t] with x hx hx'
    exact (congrArg (fun y : ℝ => y^p) hx).trans (Real.mul_rpow (by norm_num) hx')
  rw [double_int g mg, vInt g, vInt]
  linear_combination (1/2)*e

theorem second_moment (t : Converges3) (p : ℝ) :
    (∫ x, (1/2 * R3 (2*x)) ^ p ∂V) = (1/2:ℝ)^p * ∫ x, R3 x ^ p ∂V := by
  rw [double_int (fun x => (1/2 * R3 x)^p) ((measurable_const.mul measR).pow_const _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_smul_measure (r3_nn t) (3/2:ℝ≥0∞)] with x hx
  exact Real.mul_rpow (by norm_num) hx

end Syracuse

