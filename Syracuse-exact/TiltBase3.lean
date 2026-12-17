import Words3

open Finset

namespace Syracuse.Peak

private lemma letter_geometric (D : ℕ) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    (∑ e ∈ letters D, r^e) ≤ (1 - r)⁻¹ - 1 := by
  have h := (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum (insert 0 (letters D))
    (fun n _ => pow_nonneg h₀ n)
  rw [sum_insert (by simp [letters]), pow_zero, tsum_geometric_of_lt_one h₀ h₁] at h
  linarith

/-- The tilted weights on one letter have total mass at most one. -/
lemma tilt_mass (D : ℕ) : (∑ e ∈ letters D, 3 * (1/4:ℝ)^e) ≤ 1 := by
  rw [← mul_sum]
  have h := letter_geometric D (r := 1/4) (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma letter_half_le (e : ℕ) :
    (1/2:ℝ)^e * Real.sqrt (alpha e) ≤ 7/4 * (5/14)^e := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (alpha_pos e).le, alpha, pow_right_comm (1/2:ℝ) e 2,
    ← mul_div_assoc, mul_comm _ 3, mul_div_assoc, ← div_pow, mul_pow,
    pow_right_comm (5/14:ℝ) e 2]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by norm_num)

/-- The half moment contracts uniformly in the letter cutoff. -/
theorem half_mass (D : ℕ) :
    (∑ e ∈ letters D, (1/2:ℝ)^e * Real.sqrt (alpha e)) ≤ 99/100 := by
  refine (sum_le_sum (fun e _ => letter_half_le e)).trans ?_
  rw [← mul_sum]
  have h := letter_geometric D (r := 5/14) (by norm_num) (by norm_num)
  norm_num at h
  linarith

#print axioms half_mass

end Syracuse.Peak

