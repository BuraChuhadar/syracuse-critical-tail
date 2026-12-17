import Operator3

open MeasureTheory Finset
namespace Syracuse.Peak

/-- Bound the finite p-series by telescoping, retaining an explicit constant. -/
private lemma square_series (m : ℕ) :
    (∑ j ∈ range m, 1 / ((j:ℝ)+1)^2) ≤ 2 := by
  suffices (∑ j ∈ range m, 1 / ((j:ℝ)+1)^2) + 2 / ((m:ℝ)+1) ≤ 2 from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction m with
  | zero => norm_num
  | succ m ih =>
    have step : 1 / ((m:ℝ)+1)^2 + 2 / ((m:ℝ)+1+1) ≤ 2 / ((m:ℝ)+1) := by
      have hm : 0 ≤ (m:ℝ) := by positivity
      field_simp
      linarith
    rw [sum_range_succ, Nat.cast_succ, add_assoc]
    exact (add_le_add le_rfl step).trans ih

private lemma weighted_cauchy (m : ℕ) (u : ℕ → ℝ) :
    (∑ j ∈ range m, u j)^2 ≤ 2 * ∑ j ∈ range m, ((j:ℝ)+1)^2 * (u j)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range m)
    (fun j => 1 / ((j:ℝ)+1)) (fun j => ((j:ℝ)+1) * u j)
  have eq (j : ℕ) : 1 / ((j:ℝ)+1) * (((j:ℝ)+1) * u j) = u j := by field_simp
  simp only [eq, div_pow, one_pow, mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (square_series m)
    (sum_nonneg fun j _ => by positivity))

/-- A uniform square bound for sums of fields with sixth-power decay. -/
theorem weighted_bound : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ f : ℕ → Field3,
    (∀ j, Nice (f j)) → ∀ C : ℝ, 0 < C →
    (∀ j ∈ range (n+1), sq (f j) ≤ C / ((j:ℝ)+1)^6) →
    sq (fun x => ∑ j ∈ range (n+1), f j x) ≤ K * C := by
  refine ⟨4, by norm_num, ?_⟩
  intro n f hf C hC hd
  let g := fun (j : ℕ) x => ((j:ℝ)+1)^2 * (f j x)^2
  have ig (j : ℕ) : Integrable (g j) H := (hf j).square.const_mul _
  have hi := integrable_finsetSum (range (n+1)) fun j _ => ig j
  have eg (j : ℕ) (hj : j ∈ range (n+1)) :
      (∫ x, g j x ∂H) ≤ C * (1 / ((j:ℝ)+1)^2) := by
    unfold g
    rw [integral_const_mul]
    calc
      _ ≤ ((j:ℝ)+1)^2 * (C / ((j:ℝ)+1)^6) :=
        mul_le_mul_of_nonneg_left (hd j hj) (sq_nonneg _)
      _ = C * (1 / ((j:ℝ)+1)^4) := by field_simp
      _ ≤ _ := by
        have hj1 : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (by positivity)
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ hj1 (by decide : 2 ≤ 4))) hC.le
  calc
    _ ≤ ∫ x, 2 * ∑ j ∈ range (n+1), g j x ∂H := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hi.const_mul 2) ?_
      exact ae_of_all _ fun x => weighted_cauchy (n+1) (fun j => f j x)
    _ = 2 * ∑ j ∈ range (n+1), ∫ x, g j x ∂H := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ => ig j]
    _ ≤ 2 * ∑ j ∈ range (n+1), C * (1 / ((j:ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum eg) (by norm_num)
    _ ≤ 4 * C := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (square_series (n+1)) hC.le]

#print axioms weighted_bound

end Syracuse.Peak
