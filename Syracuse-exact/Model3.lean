import Fields3
import Averages3

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Syracuse

theorem identify_density (h : Summable diff3) : Converges3 ∧ SyracuseDensity density3 := by
  obtain ⟨ρ,hd,ht⟩ := series_density_of_variation h
  have e : ∀ᵐ x ∂H, Tendsto (fun n => rN n x) atTop (𝓝 (2/3 * ρ x)) := by
    filter_upwards [ht] with x hx
    apply ((tendsto_const_nhds (x := (2/3:ℝ))).mul hx).congr'
    filter_upwards with n
    simp only [rN,mass3,dens3,ZMod.natCast_zmod_val]
  have eq : density3 =ᵐ[H] ρ := by
    filter_upwards [e] with x hx
    change 3/2 * R3 x = ρ x
    rw [show R3 x = 2/3 * ρ x from hx.limsup_eq]
    ring
  refine ⟨?_,hd.1.congr eq.symm,?_,?_⟩
  · unfold Converges3
    filter_upwards [e] with x hx
    rw [show R3 x = 2/3 * ρ x from hx.limsup_eq]
    exact hx
  · filter_upwards [eq,hd.2.1] with x hx hy
    exact hx.symm ▸ hy
  · intro m i
    exact (integral_congr_ae (ae_restrict_of_ae eq)).trans (hd.2.2 m i)

noncomputable def exactCells (hd : SyracuseDensity density3) :
    Cells V R3 lawMeans 16 := by
  have hi : Integrable R3 H := by
    apply (hd.1.const_mul (2/3:ℝ)).congr
    filter_upwards with x
    change 2/3 * (3/2 * R3 x) = R3 x
    ring
  apply makeCells lawMeans R3 hi
  intro i hi'
  have same : {x | (red 17 x).val = i} = {x | red 17 x = (i : ZMod (3^17))} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro e
      rw [← e,ZMod.natCast_zmod_val]
    · intro e
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt hi']
  rw [same, ← integral_const_mul]
  exact congrArg (fun y : ℝ => 2*3^16 * y) (hd.2.2 17 i)

private theorem branch_power {a b : Tri → ℝ} (ma : Measurable a)
    (ha : ∀ᵐ x ∂V, 0 ≤ a x) (hb : ∀ᵐ x ∂V, 0 ≤ b x)
    (hr : ∀ᵐ x ∂V, R3 x = a x + b x) {p : ℝ} (hp : 0 < p)
    (hi : Integrable (fun x => R3 x ^ p) V) :
    Integrable (fun x => a x ^ p) V := by
  refine hi.mono' (ma.pow_const p).aestronglyMeasurable ?_
  filter_upwards [ha,hb,hr] with x h1 h2 he
  rw [he,Real.norm_of_nonneg (Real.rpow_nonneg h1 p)]
  exact Real.rpow_le_rpow h1 (le_add_of_nonneg_right h2) hp.le

/-- No distributional parameters remain once the subcritical moments exist. -/
noncomputable def exactMoments (t : Converges3)
    (hi : ∀ p : ℝ, 1 < p → p < 2 → Integrable (fun x => R3 x ^ p) V) :
    MomentLaw V R3 := by
  let f := fun x : Tri => B3 (2*x)
  let b := fun x : Tri => (1/2:ℝ) * R3 (2*x)
  have mf : Measurable f := measB.comp double_mp.measurable
  have mb : Measurable b := measurable_const.mul (measR.comp double_mp.measurable)
  have h := Measure.ae_smul_measure (two_branches t) (3/2:ℝ≥0∞)
  have ha : ∀ᵐ x ∂V, 0 ≤ f x := h.mono fun _ hx => hx.1
  have hb : ∀ᵐ x ∂V, 0 ≤ b x := h.mono fun _ hx => hx.2.1
  have hr : ∀ᵐ x ∂V, R3 x = f x + b x := h.mono fun _ hx => hx.2.2
  have hr' : ∀ᵐ x ∂V, R3 x = b x + f x := hr.mono fun _ hx => hx.trans (add_comm _ _)
  refine ⟨f,b,mask,mf.aemeasurable,mb.aemeasurable,ha,hb,hr,?_,
    ae_of_all _ support_mask,mask_i,mask_mass,hi,?_,?_,?_,?_⟩
  · exact ae_of_all _ fun x => by unfold mask; split <;> norm_num
  · exact fun p hp hp' => branch_power mf ha hb hr (by linarith) (hi p hp hp')
  · exact fun p hp hp' => branch_power mb hb ha hr' (by linarith) (hi p hp hp')
  · exact fun p hp _ => first_moment t p hp
  · exact fun p _ _ => second_moment t p

#print axioms exactMoments
#print axioms exactCells
end Syracuse

