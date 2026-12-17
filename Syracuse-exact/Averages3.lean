import Haar3
import Law3
import Converge3
import Mathlib.Analysis.PSeries

open MeasureTheory Filter Topology TaoCollatz
open scoped ENNReal
namespace Syracuse

/-- The Haar density on the level n quotient of the independent geometric series. -/
noncomputable def dens3 (n : ℕ) (x : Tri) : ℝ :=
  (3:ℝ)^n * ((syracZ n) (red n x)).toReal

theorem dens3_int (n : ℕ) : Integrable (dens3 n) H :=
  red_integrable n (fun i => (3:ℝ)^n * ((syracZ n) i).toReal)

/-- Distances between successive lifted probability vectors. -/
noncomputable def diff3 (n : ℕ) : ℝ :=
  ∑ i : ZMod (3^(n+1)), |((syracZ (n+1)) i).toReal -
    (3:ℝ)^((n:ℤ)-((n+1:ℕ):ℤ)) *
    ((syracZ n) (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3^n)) i)).toReal|

theorem dens3_gap (n : ℕ) :
    (∫ x, ‖dens3 (n+1) x - dens3 n x‖ ∂H) = diff3 n := by
  let π := ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ n)) (ZMod (3^n))
  let g := fun i => |((syracZ (n+1)) i).toReal -
      (3:ℝ)^((n:ℤ)-((n+1:ℕ):ℤ)) * ((syracZ n) (π i)).toReal|
  have e : (fun x => ‖dens3 (n+1) x - dens3 n x‖) =
      fun x => (3:ℝ)^(n+1) * g (red (n+1) x) := by
    funext x
    have cast : π (red (n+1) x) = red n x := red_cast (Nat.le_succ n) x
    simp only [g, dens3, cast, Real.norm_eq_abs]
    rw [show (n:ℤ)-((n+1:ℕ):ℤ) = -1 by omega, zpow_neg_one, pow_succ]
    conv_rhs => lhs; rw [← abs_of_pos (by positivity : 0 < (3:ℝ)^n * 3)]
    rw [← abs_mul]
    congr 1
    ring
  rw [e, integral_const_mul, red_int, mul_div_cancel₀ _ (by positivity)]
  rfl

/-- On every coarser cylinder the density already gives the exact marginal. -/
theorem dens3_cylinder {m n : ℕ} (h : m ≤ n) (j : ZMod (3^m)) :
    (∫ x in {x | red m x = j}, dens3 n x ∂H) = ((syracZ m) j).toReal := by
  classical
  let π := ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3^m))
  let g := fun i => if π i = j then ((syracZ n) i).toReal else 0
  have meas : MeasurableSet {x | red m x = j} := (red_meas m) (measurableSet_singleton _)
  have eq : {x | red m x = j}.indicator (dens3 n) =
      fun x => (3:ℝ)^n * g (red n x) := by
    funext x
    have cast : π (red n x) = red m x := red_cast h x
    simp only [Set.indicator, Set.mem_ofPred_eq, g, cast, dens3, mul_ite, mul_zero]
    congr!
  have proj : (∑ i, g i) = ((syracZ m) j).toReal := by
    have hh := congrArg (fun p : PMF (ZMod (3^m)) => (p j).toReal) (syracZ_map_cast h)
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by
      split
      · exact (syracZ n).apply_ne_top a
      · exact ENNReal.zero_ne_top)] at hh
    refine Eq.trans ?_ hh
    apply Finset.sum_congr rfl
    intro i _
    simp only [g, π, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    split <;> split <;> first | rfl | solve_by_elim
  rw [← integral_indicator meas, eq, integral_const_mul, red_int,
    mul_div_cancel₀ _ (by positivity), proj]

/-- The law is specified by all its finite marginals. Each is the actual
    pushforward of the iid geometric exponent vector, with no mixing premise. -/
def SyracuseDensity (ρ : Tri → ℝ) : Prop :=
  Integrable ρ H ∧ (∀ᵐ x ∂H, 0 ≤ ρ x) ∧
    ∀ m : ℕ, ∀ j : ZMod (3^m), (∫ x in {x | red m x = j}, ρ x ∂H) =
      ((syracZ m) j).toReal

theorem series_density_of_variation (h : Summable diff3) :
    ∃ ρ, SyracuseDensity ρ ∧
      ∀ᵐ x ∂H, Tendsto (fun n => dens3 n x) atTop (𝓝 (ρ x)) := by
  obtain ⟨ρ,hi,ht,hs⟩ := variation_limit dens3 dens3_int (h.congr (fun n => (dens3_gap n).symm))
  refine ⟨ρ,⟨hi,?_,?_⟩,ht⟩
  · filter_upwards [ht] with x hx
    exact ge_of_tendsto hx (Eventually.of_forall fun n =>
      mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  · intro m j
    apply tendsto_nhds_unique (hs _)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (dens3_cylinder hn j).symm

#print axioms series_density_of_variation
end Syracuse

