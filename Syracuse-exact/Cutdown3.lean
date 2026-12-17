import Block3
import TiltBase3

open MeasureTheory Finset Filter
namespace Syracuse.Peak
noncomputable section

def quietPart (D n : ℕ) (b : ℝ) := out (quiet D n b) (jump 0)
def omitPart (D n : ℕ) (b : ℝ) (x : Tri) := block D n x - quietPart D n b x
def rate (K : ℝ) (n : ℕ) : ℝ := K / ((n:ℝ)+2000)^8

lemma nice_quiet (D n : ℕ) (b : ℝ) : Nice (quietPart D n b) := (nice_jump 0).out _
lemma nice_omit (D n : ℕ) (b : ℝ) : Nice (omitPart D n b) :=
  (nice_block D n).sub (nice_quiet D n b)

lemma rate_pos {K : ℝ} (hK : 0 < K) (n : ℕ) : 0 < rate K n := by unfold rate; positivity
lemma rate_step {K : ℝ} (hK : 0 < K) (n : ℕ) : 99/100 * rate K n ≤ rate K (n+1) := by
  have z : (99:ℝ)/100 * ((n:ℝ)+1+2000)^8 ≤ ((n:ℝ)+2000)^8 := by
    have a := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (n:ℝ)+1+2000)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        (n:ℝ)+1+2000 ≤ 2001/2000*((n:ℝ)+2000)) 8
    rw [mul_pow] at a
    linarith [show (0:ℝ) ≤ ((n:ℝ)+2000)^8 by positivity]
  unfold rate
  rw [Nat.cast_succ]
  field_simp
  linarith

lemma l1_sub {h g : Field3} (a : Nice h) (b : Nice g) :
    l1 (fun x => h x - g x) ≤ l1 h + l1 g := by
  unfold l1
  rw [← integral_add a.integrable.abs b.integrable.abs]
  exact integral_mono (a.sub b).integrable.abs (Integrable.add a.integrable.abs b.integrable.abs)
    (fun x => abs_sub _ _)

lemma omit_step (D n : ℕ) (b : ℝ) :
    l1 (omitPart D (n+1) b) ≤ ∑ e ∈ letters D,
      (1/2:ℝ)^e * l1 (if alpha e < b then omitPart D n (b/alpha e) else block D n) := by
  let g := fun e => if alpha e < b then omitPart D n (b/alpha e) else block D n
  have mg (e : ℕ) : Nice (g e) := by
    unfold g
    split
    · exact nice_omit _ _ _
    exact nice_block _ _
  have q (x : Tri) : omitPart D (n+1) b x = ∑ e ∈ letters D, branch e (g e) x := by
    rw [omitPart,block_succ,quietPart,quiet,out_grow,← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases p : alpha e < b
    · simp only [g,ite_eq_left p,branch_sub]; rfl
    have z : branch e (out ∅ (jump 0)) x = 0 := by
      rw [branch_single]
      rcases pull_range [e] x with z|⟨y,z⟩ <;> simp [z,out]
    simp only [g,ite_eq_right p,z,sub_zero]
  have i (e : ℕ) (_ : e ∈ letters D) : Integrable (fun x => |branch e (g e) x|) H :=
    ((mg e).branch e).integrable.abs
  refine le_trans (b := ∫ x, ∑ e ∈ letters D, |branch e (g e) x| ∂H) ?_ ?_
  · apply integral_mono (nice_omit D (n+1) b).integrable.abs (integrable_finsetSum _ i)
    intro x
    simp only [q]
    exact abs_sum_le_sum_abs _ _
  rw [integral_finsetSum _ i]
  exact le_of_eq (sum_congr rfl fun e _ => branch_l1 e (mg e).1)

theorem quiet_l1 {K : ℝ} (hK : 0 < K)
    (base : ∀ n : ℕ, ∀ᶠ D : ℕ in atTop, l1 (block D n) ≤ rate K n) (n : ℕ) :
    ∀ᶠ D : ℕ in atTop, l1 (quietPart D n 1) ≤ 2 * rate K n := by
  have claim (j : ℕ) : ∀ᶠ D : ℕ in atTop, ∀ b : ℝ, 1 ≤ b →
      l1 (omitPart D j b) ≤ rate K j / Real.sqrt b := by
    induction j with
    | zero =>
      filter_upwards with D b hb
      have : l1 (omitPart D 0 b) = 0 := by simp [l1,omitPart,block,quietPart,quiet,full]
      rw [this]
      exact div_nonneg (rate_pos hK 0).le (Real.sqrt_nonneg _)
    | succ j ih =>
      filter_upwards [ih,base j] with D hd hp b hb
      have bp : 0 < b := by linarith
      have br : 0 < Real.sqrt b := Real.sqrt_pos.mpr bp
      have r := rate_pos hK j
      apply (omit_step D j b).trans
      apply le_trans (b := (∑ e ∈ letters D, (1/2:ℝ)^e * Real.sqrt (alpha e)) * (rate K j / Real.sqrt b))
      · rw [sum_mul]
        apply sum_le_sum
        intro e _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have ep := alpha_pos e
        split
        · rename_i he
          apply (hd _ ((one_le_div ep).mpr he.le)).trans
          rw [Real.sqrt_div bp.le,div_div_eq_mul_div]
          exact le_of_eq (by ring)
        rename_i he
        apply hp.trans
        rw [← mul_div_assoc,le_div_iff₀ br,mul_comm (Real.sqrt (alpha e))]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_gt he)) r.le
      apply (mul_le_mul_of_nonneg_right (half_mass D) (by positivity : 0 ≤ rate K j / Real.sqrt b)).trans
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (rate_step hK j) br.le
  filter_upwards [base n,claim n] with D hp hd
  have z := hd 1 le_rfl
  rw [Real.sqrt_one,div_one] at z
  have t := l1_sub (nice_block D n) (nice_omit D n 1)
  have e : (fun x => block D n x - omitPart D n 1 x) = quietPart D n 1 := by
    funext x; unfold omitPart; ring
  rw [e] at t
  linarith

end
end Syracuse.Peak
