import Words3
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Induction

open Finset
namespace Syracuse.Peak

private lemma positive_letters {D n : ℕ} {w : Word} (h : w ∈ full D n) :
    ∀ e ∈ w, 0 < e := by
  induction n generalizing w with
  | zero => simp [full] at h; simp [h]
  | succ n ih =>
    rw [full, mem_grow] at h
    obtain ⟨a,ha,u,hu,rfl⟩ := h
    intro e he
    rcases List.mem_cons.mp he with rfl | h'
    · exact (mem_Icc.mp ha).1
    · exact ih hu e h'

private lemma num_snoc (w : Word) (e : ℕ) :
    num (w ++ [e]) = 2^e * num w + 3^w.length := by
  induction w with
  | nil => simp [num]
  | cons a w ih =>
    simp only [List.cons_append, num, List.sum_append, List.sum_singleton, List.length_cons,
      ih, pow_add, pow_succ]
    ring

private lemma num_odd {w : Word} (h : ∀ e ∈ w, 0 < e) (hne : w ≠ []) : Odd (num w) := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w e _ =>
    rw [num_snoc]
    have he := h e (by simp)
    exact ((even_two.pow_of_ne_zero he.ne').mul_right _).add_odd
      (show Odd (3:ℕ) from ⟨1,rfl⟩).pow

private lemma exp_ge {a b x y : ℕ} (hx : Odd x) (h : 2^a * x = 2^b * y) : b ≤ a := by
  by_contra h'
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ b by omega)
  have hh : 2^a * x = 2^a * (2 * (2^c*y)) := by
    rw [h, hc, pow_add, pow_succ]
    ring
  exact hx.not_two_dvd_nat ⟨_, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a) hh⟩

/-- The last exponent is the exact power of two dividing the numerator minus
the last power of three. Repeat until the sum determines the first exponent. -/
private lemma num_injective {v w : Word} (hv : ∀ e ∈ v, 0 < e) (hw : ∀ e ∈ w, 0 < e)
    (hl : v.length = w.length) (hd : v.sum = w.sum) (hn : num v = num w) : v = w := by
  induction v using List.reverseRecOn generalizing w with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | append_singleton v a ih =>
    induction w using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton w b _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
      simp only [List.sum_append, List.sum_singleton] at hd
      rw [num_snoc, num_snoc, hl] at hn
      have he := Nat.add_right_cancel hn
      have pv : ∀ e ∈ v, 0 < e := fun e h => hv e (List.mem_append_left _ h)
      have pw : ∀ e ∈ w, 0 < e := fun e h => hw e (List.mem_append_left _ h)
      by_cases h : v = []
      · have hw0 : w = [] := List.length_eq_zero_iff.mp (by rw [← hl, h]; rfl)
        subst v w
        simpa using hd
      have h' : w ≠ [] := by
        intro h'
        exact h (List.length_eq_zero_iff.mp (by rw [hl, h']; rfl))
      have hab := le_antisymm (exp_ge (num_odd pw h') he.symm) (exp_ge (num_odd pv h) he)
      subst b
      have hnum := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a) he
      rw [ih pv pw hl (Nat.add_right_cancel hd) hnum]

/-- Distinct words of fixed length and total exponent in the same residue
class have reversed coordinates at least one unit apart. -/
theorem separated {D n : ℕ} {v w : Word} (hv : v ∈ full D n) (hw : w ∈ full D n)
    (hd : v.sum = w.sum) (hne : v ≠ w)
    (hc : (num v : ZMod (3^n)) = (num w : ZMod (3^n))) :
    1 ≤ |rev v - rev w| := by
  rw [ZMod.natCast_eq_natCast_iff] at hc
  rw [rev, rev, len hv, len hw, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (3:ℝ)^n),
    le_div_iff₀ (by positivity), one_mul]
  apply le_of_not_gt
  intro h
  have h' : |(num v : ℤ) - num w| < (↑(3^n : ℕ) : ℤ) := by exact_mod_cast h
  exact hne (num_injective (positive_letters hv) (positive_letters hw)
    ((len hv).trans (len hw).symm) hd (hc.symm.eq_of_abs_lt h').symm)

#print axioms separated

end Syracuse.Peak
