import TiltBase3

open Finset

namespace Syracuse.Peak

lemma full_tilt_mass (D n : ℕ) : (∑ w ∈ full D n, tilt w) ≤ 1 := by
  induction n with
  | zero => simp [full, tilt, amp]
  | succ n ih =>
    rw [full, sum_grow]
    simp only [tilt_cons, ← mul_sum]
    rw [← sum_mul]
    exact (mul_le_of_le_one_left (sum_nonneg fun w _ => tilt_nn w) (tilt_mass D)).trans ih

/-- The half moment decays geometrically, uniformly in the alphabet. -/
lemma full_half_mass (D n : ℕ) :
    (∑ w ∈ full D n, prob w * Real.sqrt (amp w)) ≤ (99/100:ℝ)^n := by
  induction n with
  | zero => simp [full, prob, amp]
  | succ n ih =>
    rw [full, sum_grow, pow_succ']
    calc
      _ = (∑ e ∈ letters D, (1/2:ℝ)^e * Real.sqrt (alpha e)) *
          ∑ w ∈ full D n, prob w * Real.sqrt (amp w) := by
        rw [sum_mul]
        refine sum_congr rfl fun e _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [prob_cons, amp_cons, Real.sqrt_mul (alpha_pos e).le]
        ring
      _ ≤ _ := mul_le_mul (half_mass D) ih
        (sum_nonneg fun w _ => mul_nonneg (prob_nn w) (Real.sqrt_nonneg _)) (by norm_num)

/-- In the increment of the squared reverse coordinate the multiplier of
the tail cancels against the tilt. The half moment bounds the result. -/
private lemma rev_energy_step {D n : ℕ} {b : ℝ} {w : Word} (e : ℕ) (hb : 1 ≤ b)
    (hw : w ∈ peak D n b) :
    tilt w * (1 + (rev (e::w))^2) ≤ tilt w * (1 + (rev w)^2) +
      (2*(n:ℝ)+1) * (prob w * Real.sqrt (amp w)) := by
  have ha : 1 ≤ amp w := hb.trans (peak_amp hw)
  have hp := amp_pos w
  have hδ : 1 / (3*amp w) ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < 3*amp w)).mpr (by linarith)
  have hf : (1 / (3*amp w) + 2*rev w) / 3 ≤ (2*(n:ℝ)+1) * Real.sqrt (amp w) := by
    refine le_trans (b := 2*(n:ℝ)+1) ?_
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr ha))
    linarith [peak_rev hw, Nat.cast_nonneg (α := ℝ) n]
  calc
    _ = tilt w * (1 + (rev w)^2) + prob w * ((1 / (3*amp w) + 2*rev w) / 3) := by
      rw [tilt_eq, rev_cons]
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_left_comm (2*(n:ℝ)+1) (prob w)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hf (prob_nn w)) _

private lemma peak_branch_energy (D n e : ℕ) (b : ℝ) (hb : 1 ≤ b) :
    (∑ w ∈ peak D n b, tilt (e::w) * (1 + (rev (e::w))^2)) ≤
      (3 * (1/4:ℝ)^e) * ((∑ w ∈ peak D n b, tilt w * (1 + (rev w)^2)) +
        (2*(n:ℝ)+1) * (99/100)^n) := by
  have hhalf : (∑ w ∈ peak D n b, prob w * Real.sqrt (amp w)) ≤ (99/100:ℝ)^n := by
    refine le_trans ?_ (full_half_mass D n)
    exact sum_le_sum_of_subset_of_nonneg (fun _ hw => peak_sub hw)
      (fun w _ _ => mul_nonneg (prob_nn w) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ w ∈ peak D n b, (3 * (1/4:ℝ)^e) * (tilt w * (1 + (rev w)^2) +
          (2*(n:ℝ)+1) * (prob w * Real.sqrt (amp w))) := by
      refine sum_le_sum fun w hw => ?_
      rw [tilt_cons, mul_assoc]
      exact mul_le_mul_of_nonneg_left (rev_energy_step e hb hw) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hhalf (by positivity)) _) (by positivity)

/-- The exact partial sum of the initial unit and the successive
upper bounds (2n+1)(99/100)^n. -/
private noncomputable def peakBudget (n : ℕ) : ℝ :=
  19901 - (200*(n:ℝ) + 19900) * (99/100)^n

private lemma peakBudget_succ (n : ℕ) :
    peakBudget (n+1) = peakBudget n + (2*(n:ℝ)+1) * (99/100)^n := by
  unfold peakBudget
  rw [Nat.cast_succ, pow_succ]
  ring

private lemma peak_tilt_at (D n : ℕ) (b : ℝ) :
    (∑ w ∈ peak D n b, tilt w * (1 + (rev w)^2)) ≤ peakBudget n := by
  induction n generalizing b with
  | zero =>
    rw [peak]
    split <;> norm_num [peakBudget, tilt, amp, rev, num]
  | succ n ih =>
    have h₀ : 0 ≤ peakBudget n :=
      le_trans (sum_nonneg fun w _ => mul_nonneg (tilt_nn w) (by positivity)) (ih b)
    have h₁ : 0 ≤ peakBudget (n+1) := by rw [peakBudget_succ]; positivity
    rw [peak, sum_grow]
    calc
      _ ≤ ∑ e ∈ letters D, (3 * (1/4:ℝ)^e) * peakBudget (n+1) := by
        refine sum_le_sum fun e _ => ?_
        let c := max 1 (b / alpha e)
        refine (peak_branch_energy D n e c (le_max_left _ _)).trans ?_
        rw [peakBudget_succ]
        exact mul_le_mul_of_nonneg_left (add_le_add_left (ih c) _) (by positivity)
      _ ≤ peakBudget (n+1) := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left h₁ (tilt_mass D)

/-- The tilted second moment on peak words is bounded uniformly
in both word length and letter cutoff. -/
theorem peak_tilt_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ D n : ℕ,
      (∑ w ∈ peak D n 1, tilt w * (1 + (rev w)^2)) ≤ C := by
  refine ⟨19901, by norm_num, fun D n => (peak_tilt_at D n 1).trans ?_⟩
  exact sub_le_self _ (by positivity)

#print axioms peak_tilt_bound

end Syracuse.Peak

