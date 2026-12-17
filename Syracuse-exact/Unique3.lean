import Haar3
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! The residue cylinders determine every integrable density up to null sets. -/

open MeasureTheory Set TopologicalSpace

namespace Syracuse

/-- All single residue classes, allowing every level of the inverse system. -/
def cylinders : Set (Set Tri) :=
  {s | ∃ n : ℕ, ∃ i : ZMod (3^n), s = {x | red n x = i}}

private theorem red_eq_iff_dist (n : ℕ) (x y : Tri) :
    red n x = red n y ↔ dist x y ≤ ((3 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  unfold red
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, dist_eq_norm]

/-- The residue classes are open and give arbitrarily small neighborhoods. -/
theorem cylinders_basis : IsTopologicalBasis cylinders := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro s ⟨n, i, rfl⟩
    refine Metric.isOpen_iff.mpr fun x hx => ⟨((3 : ℕ) : ℝ) ^ (-(n : ℤ)), by positivity, ?_⟩
    intro y hy
    exact ((red_eq_iff_dist n y x).mpr (Metric.mem_ball.mp hy).le).trans hx
  · intro x U hx hU
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 3 hε
    refine ⟨{y | red n y = red n x}, ⟨n, red n x, rfl⟩, rfl, ?_⟩
    intro y hy
    exact h (Metric.mem_ball.mpr (((red_eq_iff_dist n y x).mp hy).trans_lt hn))

private theorem red_coarser {m n : ℕ} (h : m ≤ n) {x y : Tri}
    (hx : red n x = red n y) : red m x = red m y := by
  rw [← red_cast h x, ← red_cast h y, hx]

/-- Two meeting cylinders are nested. -/
theorem cylinders_pi : IsPiSystem cylinders := by
  rintro s ⟨m, i, rfl⟩ t ⟨n, j, rfl⟩ ⟨x, (hx : red m x = i), (hy : red n x = j)⟩
  rcases le_total m n with h | h
  · refine ⟨n, j, inter_eq_right.mpr ?_⟩
    intro y hy'
    exact (red_coarser h ((show red n y = j from hy').trans hy.symm)).trans hx
  · refine ⟨m, i, inter_eq_left.mpr ?_⟩
    intro y hx'
    exact (red_coarser h ((show red m y = i from hx').trans hx.symm)).trans hy

theorem cylinders_generate : (inferInstance : MeasurableSpace Tri) =
    MeasurableSpace.generateFrom cylinders :=
  BorelSpace.measurable_eq.trans cylinders_basis.borel_eq_generateFrom

/-- Equality on residue cylinders extends to all measurable sets by the
π-system theorem, so the two integrable functions agree almost everywhere. -/
theorem unique_density {f g : Tri → ℝ} (hf : Integrable f H) (hg : Integrable g H)
    (eq : ∀ n : ℕ, ∀ i : ZMod (3^n), (∫ x in {x | red n x = i}, f x ∂H) =
      ∫ x in {x | red n x = i}, g x ∂H) : f =ᵐ[H] g := by
  have total : (∫ x, f x ∂H) = ∫ x, g x ∂H := by
    have hu : {x | red 0 x = 0} = univ := by
      apply eq_univ_iff_forall.mpr
      intro x
      apply (ZMod.val_eq_zero (red 0 x)).mp
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (ZMod.val_lt (red 0 x)))
    simpa only [hu, setIntegral_univ] using eq 0 0
  apply Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg
  intro s hs _
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => (∫ x in t, f x ∂H) = ∫ x in t, g x ∂H)
    cylinders_generate cylinders_pi ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro t ⟨n, i, rfl⟩
    exact eq n i
  · intro t ht ih
    rw [setIntegral_compl ht hf, setIntegral_compl ht hg, total, ih]
  · intro t hd ht ih
    rw [integral_iUnion ht hd hf.integrableOn, integral_iUnion ht hd hg.integrableOn]
    exact tsum_congr ih

end Syracuse
