import Model3

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Syracuse

/-- The extended-real formulation also covers an unbounded rescaled tail. -/
noncomputable def criticalTail (d : Tri → ℝ) : ℝ≥0∞ :=
  limsup (fun t : ℝ => ENNReal.ofReal (t^2 * H.real {x | t < d x})) atTop

theorem same_tail {a b : Tri → ℝ} (e : a =ᵐ[H] b) : criticalTail a = criticalTail b := by
  have h (t : ℝ) : H.real {x | t < a x} = H.real {x | t < b x} := by
    unfold Measure.real
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [e] with x hx
    simp only [hx]
  simp only [criticalTail, h]

private theorem tail_cap (c : ℝ) (hc : 0 ≤ c)
    (h : criticalTail density3 ≤ ENNReal.ofReal c) (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, t^2 * V.real {x | t < R3 x} ≤ 2/3*c+ε := by
  have lt := h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (show 0 < c+ε by linarith)).mpr
    (lt_add_of_pos_right c he))
  unfold criticalTail at lt
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt lt)
  refine ⟨max T 1, by exact lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t ht
  obtain ⟨a,b⟩ := max_le_iff.mp ht
  have aux := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < c+ε)).mp
    (hT (3/2*t) (by linarith))
  have eq : {x | 3/2*t < density3 x} = {x | t < R3 x} := by
    ext x
    simp only [Set.mem_ofPred_eq,density3]
    constructor <;> intro h' <;> linarith
  rw [eq] at aux
  have v (s : Set Tri) : V.real s = 3/2 * H.real s := by
    rw [V,measureReal_def, measureReal_def, smul_apply,smul_eq_mul,
      ENNReal.toReal_mul]
    norm_num
  rw [v]
  linarith only [aux,he]

/-- Separates the purely mathematical implication from the mixing theorem
    and the finite integer certificate. -/
theorem critical_reduction (variation : Summable diff3) (pass : passes 16 = true) :
    ENNReal.ofReal (54759/100000) < criticalTail density3 := by
  obtain ⟨t,hd⟩ := identify_density variation
  by_contra! h
  have cap (ε : ℝ) (he : 0 < ε) :
      ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, t^2 * V.real {x | t < R3 x} ≤ 36506/100000+ε := by
    obtain ⟨T,hT,hc⟩ := tail_cap _ (by norm_num) h ε he
    exact ⟨T,hT,fun s hs => by linarith only [hc s hs]⟩
  have hr : 0 ≤ᵐ[V] R3 := Measure.ae_smul_measure (r3_nn t) _
  have one := unit_cap (r := R3) (ae_of_all _ r3_zero)
  have pr (ε : ℝ) (he : 0 < ε) :
      ∃ T : ℝ, 0 < T ∧ ∀ p : ℝ, 1 < p → p < 2 →
        Integrable (fun x => R3 x ^ p) V ∧ (∫ x, R3 x ^ p ∂V) ≤
          T^p + p*(36506/100000+ε)*T^(p-2)/(2-p) := by
    obtain ⟨T,hT,hc⟩ := cap ε he
    exact ⟨T,hT,fun _ hp hp' => power_from_tail hr measR.aemeasurable one hT
      (by linarith : (0:ℝ) ≤ 36506/100000+ε) hp hp' hc⟩
  obtain ⟨_,_,hi⟩ := pr 1 zero_lt_one
  let S := exactMoments t (fun p hp hp' => (hi p hp hp').1)
  apply lt_irrefl (36506/100000:ℝ)
  apply moment_ceiling lawMeans (exactCells hd) S _ (by norm_num) _ pass
  intro ε he
  obtain ⟨T,hT,hp⟩ := pr ε he
  exact ⟨T,hT,fun p hp1 hp2 => (hp p hp1 hp2).2⟩

#print axioms critical_reduction
end Syracuse

