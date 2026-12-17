import Rate3
import Uniform3
import Weighted3
import PeakBound3
import Energy3
import Renewal3
import Actual3

open MeasureTheory Filter Topology
open scoped ENNReal
namespace Syracuse

/-- Each level adds at most a fixed amount to the collision energy. -/
theorem bounded_increments :
    ∃ C : ℝ, ∀ n : ℕ, (∫ x, (dens3 (n+1) x - dens3 n x)^2 ∂H) ≤ C :=
  Peak.uniform_aux Peak.block_decay Peak.peak_bound Peak.weighted_bound

theorem full_density : Converges3 ∧ SyracuseDensity density3 :=
  identify_density finite_variation

theorem full_pair : RenewalPair H density3 front back :=
  concrete_pair full_density.1 full_density.2.1

theorem finite_overlap : Integrable (fun x => front x * back x) H :=
  integrable_overlap full_density.1 bounded_increments

/-- Expressed entirely in terms of the two branches for full Haar measure. -/
noncomputable def coefficient : ℝ :=
  4 * (∫ x, front x * back x ∂H) / (3 * Real.log 3 - 4 * Real.log 2)

lemma density_total : (∫ x, density3 x ∂H) = 1 := by
  have a : {x | red 0 x = 0} = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    exact (ZMod.val_eq_zero (red 0 x)).mp (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (ZMod.val_lt (red 0 x))))
  have b := full_density.2.2.2 0 0
  rw [a,setIntegral_univ,← series_class,a,measure_univ,ENNReal.toReal_one] at b
  exact b

theorem coefficient_pos : 0 < coefficient := by
  have hi := full_pair.stop_bound finite_overlap (1/2) (by norm_num)
  have a : (1:ℝ)/2 ≤ ∫ x, max (density3 x-1/2) 0 ∂H := by
    have ii := full_pair.ix.sub' (integrable_const ((1:ℝ)/2))
    have k := integral_mono ii ii.pos_part (fun x => le_max_left _ _)
    rw [integral_sub full_pair.ix (integrable_const _),density_total,integral_const,
      probReal_univ,one_smul] at k
    exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1-1/2) k
  have h := (le_abs_self _).trans hi
  unfold stop at h
  have inter : 0 < ∫ x, front x * back x ∂H := by linarith
  exact div_pos (mul_pos (by norm_num) inter) drift_pos

theorem tail_exact :
    Tendsto (fun t : ℝ => t^2 * H.real {x | t < density3 x}) atTop (𝓝 coefficient) :=
  full_pair.finite_tail finite_overlap

/-- Complete exact asymptotic for the original series. No numerical certificate is needed. -/
theorem exact_law :
    (∀ a : ℕ → ℕ, HasSum (term3 a) (series3 a)) ∧
    Measurable density3 ∧ Integrable density3 H ∧ (∀ᵐ x ∂H, 0 ≤ density3 x) ∧
    gaps3.map series3 = H.withDensity (fun x => ENNReal.ofReal (density3 x)) ∧
    Integrable (fun x => front x * back x) H ∧
    0 < coefficient ∧
    Tendsto (fun t : ℝ => t^2 * H.real {x | t < density3 x}) atTop (𝓝 coefficient) :=
  ⟨fun a => (summable3 a).hasSum, measDensity, full_density.2.1, full_pair.nn,
    cylinder_eq_law density3 full_density.2, finite_overlap, coefficient_pos, tail_exact⟩

/-- A uniform bound for the collision energy added by one more ternary digit. -/
theorem energy_step_bound :
    ∃ C : ℝ, ∀ n : ℕ, (∫ x, (dens3 (n+1) x)^2 ∂H) -
      (∫ x, (dens3 n x)^2 ∂H) ≤ C := by
  obtain ⟨C,h⟩ := bounded_increments
  exact ⟨C,fun n => (energy_increment n) ▸ h n⟩

/-- The exact constant does not depend on the choice of density representative. -/
theorem any_exact {d : Tri → ℝ} (hi : Integrable d H) (hn : ∀ᵐ x ∂H, 0 ≤ d x)
    (law : gaps3.map series3 = H.withDensity (fun x => ENNReal.ofReal (d x))) :
    Tendsto (fun t : ℝ => t^2 * H.real {x | t < d x}) atTop (𝓝 coefficient) := by
  have a := density_of_law hi hn law
  have b := full_density.2
  have e := unique_density hi b.1 (fun n i => (a.2.2 n i).trans (b.2.2 n i).symm)
  apply tail_exact.congr'
  filter_upwards with t
  have h : {x | t < density3 x} =ᵐ[H] {x | t < d x} := by
    filter_upwards [e] with x hx
    simp only [hx]
  rw [measureReal_def,measureReal_def,measure_congr h]

#print axioms energy_step_bound
#print axioms any_exact
#print axioms bounded_increments
#print axioms finite_overlap
#print axioms coefficient_pos
#print axioms tail_exact
#print axioms exact_law
end Syracuse
