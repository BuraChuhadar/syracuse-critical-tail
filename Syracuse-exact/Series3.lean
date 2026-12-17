import Haar3

/-! The Syracuse offset as a convergent, measurable series on gap sequences. -/

open MeasureTheory Filter Finset
open scoped Topology

namespace Syracuse

private theorem two_unit : IsUnit (2 : Tri) := by
  rw [PadicInt.isUnit_iff]
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by decide)

/-- The inverse of two in the unit group, viewed in the ring. -/
noncomputable def half3 : Tri := ↑two_unit.unit⁻¹

theorem mul_half3 : (2 : Tri) * half3 = 1 := two_unit.unit.mul_inv

theorem red_half3 (n : ℕ) : red n half3 = (2 : ZMod (3^n))⁻¹ := by
  apply Eq.symm
  apply ZMod.inv_eq_of_mul_eq_one
  simpa only [map_mul, map_ofNat, map_one] using congrArg (red n) mul_half3

noncomputable def term3 (a : ℕ → ℕ) (j : ℕ) : Tri :=
  3^j * half3^(∑ i ∈ range (j+1), a i)

/-- Absolute convergence holds for every input, including sequences with zero gaps. -/
theorem summable3 (a : ℕ → ℕ) : Summable (term3 a) := by
  have h : ‖(3 : Tri)‖ < 1 := by
    have e : ‖(3 : Tri)‖ = (3 : ℝ)⁻¹ := by
      simpa only [Nat.cast_ofNat] using PadicInt.norm_p (p := 3)
    rw [e]
    norm_num
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) h) ?_
  intro j
  unfold term3
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

/-- The infinite offset associated to a gap sequence. -/
noncomputable def series3 (a : ℕ → ℕ) : Tri := ∑' j : ℕ, term3 a j

theorem measSeries : Measurable series3 := by
  apply measurable_of_tendsto_metrizable
    (f := fun k (a : ℕ → ℕ) => ∑ j ∈ range k, term3 a j)
  · intro k
    apply Finset.measurable_sum
    intro j _
    have hm : Measurable (fun a : ℕ → ℕ => ∑ i ∈ range (j+1), a i) :=
      Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
    exact (measurable_of_countable (fun m : ℕ => (3 : Tri)^j * half3^m)).comp hm
  · exact tendsto_pi_nhds.mpr fun a => (summable3 a).hasSum.tendsto_sum_nat

private theorem red_term_vanish (a : ℕ → ℕ) {n j : ℕ} (h : n ≤ j) :
    red n (term3 a j) = 0 := by
  rw [← RingHom.mem_ker]
  unfold red
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : Tri) h) _

/-- Reduction is exact at every finite level: the terms from index `n` onward
lie in the kernel, and convergence identifies the eventual residue with the limit. -/
theorem red_series (n : ℕ) (a : ℕ → ℕ) :
    red n (series3 a) = ∑ j ∈ Finset.range n,
      (3 : ZMod (3 ^ n)) ^ j * (2 : ZMod (3 ^ n))⁻¹ ^ (∑ i ∈ Finset.range (j+1), a i) := by
  have ht : Tendsto (fun k => ∑ j ∈ range k, term3 a j) atTop (𝓝 (series3 a)) :=
    (summable3 a).hasSum.tendsto_sum_nat
  obtain ⟨k, hk, hclose⟩ := ((eventually_ge_atTop n).and
    (Metric.tendsto_nhds.mp ht (((3 : ℕ) : ℝ) ^ (-(n : ℤ))) (by positivity))).exists
  have e : red n (∑ j ∈ range k, term3 a j) = red n (series3 a) := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
    unfold red
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
    exact hclose.le
  rw [← e, map_sum]
  have vanish (j : ℕ) (_ : j ∈ range k) (hj : j ∉ range n) : red n (term3 a j) = 0 :=
    red_term_vanish a (le_of_not_gt (fun he => hj (mem_range.mpr he)))
  rw [← sum_subset (range_mono hk) vanish]
  simp only [term3, map_mul, map_pow, map_ofNat, red_half3]

end Syracuse
