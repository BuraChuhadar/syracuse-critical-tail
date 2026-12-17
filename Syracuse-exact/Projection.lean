import Table
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Syracuse
open Finset

lemma checkedAt {p : ℕ → Bool} {n : ℕ} (hp : allBelow p n = true) (i : ℕ) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow] at hp
    split at hp
    · by_cases h : i = n
      · subst i; assumption
      · exact ih hp (by omega)
    · contradiction

lemma sumBelow_eq (g : ℕ → ℕ) (n a : ℕ) :
    sumBelow g n a = a + ∑ i ∈ range n, g i := by
  induction n generalizing a with
  | zero => simp [sumBelow]
  | succ n ih => rw [sumBelow, ih, sum_range_succ]; omega

/-- Class means at level m+1. Multiples of three are padded with zeroes. -/
structure Means where
  R : ℕ → ℕ → ℝ
  nonneg : ∀ m i, i < width m → 0 ≤ R m i
  one : R 0 1 = 2/3
  two : R 0 2 = 4/3
  step : ∀ m i, i < width (m+1) →
    2 * R (m+1) i = R (m+1) (2*i%width (m+1)) +
      if (2*i%width (m+1))%3 = 1 then 3 * R m ((2*i%width (m+1))/3) else 0

lemma wpos (m : ℕ) : 0 < width m := by unfold width; positivity

lemma castcheck {m i : ℕ} (h : localCheck (width (m+1)) (table m) (table (m+1)) i = true) :
    2 * (value (table (m+1)) i : ℝ) ≤
      value (table (m+1)) (2*i%width (m+1)) + (rhs (width (m+1)) (table m) i : ℝ) := by
  simp only [localCheck, decide_eq_true_eq] at h
  exact_mod_cast h

/-- Maximum principle for the cyclic part of the finite transfer equation. -/
theorem table_lower (A : Means) (m : ℕ) (pass : tests m = true) :
    ∀ i, i < width m → (value (table m) i : ℝ) ≤ scale * A.R m i := by
  induction m with
  | zero =>
    intro i hi
    change i < 3 at hi
    have h := A.nonneg 0 i hi
    have hh : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hh with rfl | rfl | rfl
    · change (0:ℝ) ≤ (scale:ℝ) * A.R 0 0
      exact mul_nonneg (Nat.cast_nonneg _) h
    · rw [A.one]
      change ((22906492245:ℕ):ℝ) ≤ ((34359738368:ℕ):ℝ) * (2/3)
      norm_num
    · rw [A.two]
      change ((45812984490:ℕ):ℝ) ≤ ((34359738368:ℕ):ℝ) * (4/3)
      norm_num
  | succ m ih =>
    rw [tests, Bool.and_eq_true] at pass
    let d := fun i => (value (table (m+1)) i : ℝ) - scale * A.R (m+1) i
    obtain ⟨j,hj,hmax⟩ := exists_max_image (range (width (m+1))) d
      ⟨0, mem_range.mpr (wpos _)⟩
    have jlt := mem_range.mp hj
    let w := 2*j % width (m+1)
    have hw : w < width (m+1) := Nat.mod_lt _ (wpos _)
    have hw' : w/3 < width m := by
      have eq : width (m+1) = width m * 3 := by unfold width; rw [pow_succ]
      rw [eq] at hw
      omega
    have sub := castcheck (checkedAt pass.2 j jlt)
    have heq := congrArg (fun x : ℝ => (scale:ℝ)*x) (A.step m j jlt)
    have prev := ih pass.1 (w/3) hw'
    have hbound := hmax w (mem_range.mpr hw)
    have hnon : d j ≤ 0 := by
      dsimp only [d,w,rhs] at *
      simp only [beq_iff_eq] at sub
      split_ifs at sub heq <;> push_cast at sub <;> linarith
    intro i hi
    exact sub_nonpos.mp ((hmax i (mem_range.mpr hi)).trans hnon)

lemma ticket_lower (x : ℕ) : ticket x ^ 5 * 2^130 ≤ x^8 := by
  unfold ticket
  split
  · simp
  · dsimp
    split
    · assumption
    · simp

lemma ticket_real {x : ℕ} {y : ℝ} (hy : 0 ≤ y) (hx : (x:ℝ) ≤ scale * y) :
    (ticket x:ℝ) ≤ weight * y ^ (8/5:ℝ) := by
  have h : (ticket x:ℝ)^5 * 2^130 ≤ (x:ℝ)^8 := by exact_mod_cast ticket_lower x
  have h' := pow_le_pow_left₀ (Nat.cast_nonneg x) hx 8
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hy]
  norm_num [scale,weight] at h h' ⊢
  linarith

/-- The finite lower bound follows just from the measured recurrence and the
    Boolean check. No approximation of a real power is assumed. -/
theorem projection_lower (A : Means) (m : ℕ) (pass : passes m = true) :
    (2241492/1000000:ℝ) * (2*3^m) ≤
      ∑ i ∈ range (width m), A.R m i ^ (8/5:ℝ) := by
  rw [passes, Bool.and_eq_true, decide_eq_true_eq] at pass
  have hscore := pass.2
  unfold score at hscore
  simp only [sumBelow_eq,zero_add] at hscore
  have ht : (2241492:ℝ)*(2*3^m)*weight ≤
      1000000 * ∑ i ∈ range (width m), (ticket (value (table m) i) : ℝ) := by
    exact_mod_cast hscore
  have hle : ∑ i ∈ range (width m), (ticket (value (table m) i) : ℝ) ≤
      weight * ∑ i ∈ range (width m), A.R m i ^ (8/5:ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => ticket_real (A.nonneg _ i (mem_range.mp hi))
      (table_lower A m pass.1 i (mem_range.mp hi))
  norm_num [weight] at ht hle
  linarith

end Syracuse

