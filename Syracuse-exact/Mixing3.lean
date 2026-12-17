import Averages3
import TaoCollatz.Sec6.MixingFromDecay

open MeasureTheory Filter Topology TaoCollatz
namespace Syracuse

/-- Apply Tao's Proposition 1.14 to successive levels with exponent two.
    Index zero has a finite contribution and is handled by the index shift. -/
theorem finite_variation : Summable diff3 := by
  obtain ⟨C,_,hC⟩ := fine_scale_mixing 2 (by norm_num)
  have series : Summable (fun k : ℕ => C * (k:ℝ)^(-(2:ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ) < -1)).mul_left C
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le ?_ ?_ ((summable_nat_add_iff 1).mpr series)
  · intro k
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · intro k
    have a := hC (k+1+1) (k+1) (Nat.le_succ _) (by omega)
    rw [osc_syracZ_eq_l1_lift] at a
    exact a

#print axioms TaoCollatz.fine_scale_mixing
#print axioms finite_variation
end Syracuse

