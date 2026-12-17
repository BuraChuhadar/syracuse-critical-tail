import Projection
import TaoCollatz.Syracuse.SyracRV

/-!
# The concrete Syracuse law and the transfer equation

Start from the law of the iid geometric offset modulo powers of three.
The finite-period recursion for this law gives a two-term equation by
telescoping. Scaling each mass by the number of unit classes then gives
the class means used by the lower-bound certificate.
-/

namespace Syracuse
open Finset TaoCollatz
open scoped ENNReal

/-- The probability of residue `i` in the finite Syracuse offset law. -/
noncomputable def mass3 (n i : ℕ) : ℝ :=
  ((syracZ n) (i : ZMod (3^n))).toReal

theorem mass_mod (n i : ℕ) : mass3 n (i % 3^n) = mass3 n i := by
  unfold mass3
  rw [ZMod.natCast_mod]

private noncomputable def jump (n i : ℕ) : ℝ :=
  if i % 3 = 1 then mass3 n (i / 3) else 0

private theorem jump_mod (n i : ℕ) : jump n (i % 3^(n+1)) = jump n i := by
  unfold jump
  rw [pow_succ', Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
    Nat.mod_mul_right_div_self, mass_mod]

private theorem jump_congr (n : ℕ) {i j : ℕ} (h : i ≡ j [MOD 3^(n+1)]) :
    jump n i = jump n j := by
  rw [← jump_mod n i, ← jump_mod n j]
  exact congrArg (jump n) h

/-- Express the finite-period recursion in real probabilities. -/
private theorem mass_sum (n i : ℕ) :
    mass3 (n+1) i = (1 - (2 : ℝ)⁻¹ ^ (2 * 3^n))⁻¹ *
      ∑ a ∈ Icc 1 (2 * 3^n), (2 : ℝ)⁻¹ ^ a * jump n (2^a * i) := by
  have hle : (2 : ℝ≥0∞)⁻¹ ^ (2 * 3^n) ≤ 1 :=
    pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
  rw [mass3, syracZ_recursion, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_sum]
  · congr 1
    apply sum_congr rfl
    intro a _
    rw [ZMod.val_natCast, ← jump_congr n ((Nat.mod_modEq i _).mul_left (2^a))]
    unfold jump
    split
    · rename_i h
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      rw [show (2^a * (i % 3^(n+1)) - 1) / 3 = (2^a * (i % 3^(n+1))) / 3 by omega]
      rfl
    · rw [ENNReal.toReal_zero, mul_zero]
  · intro a _
    split
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)))
        (PMF.apply_ne_top _ _)
    · exact ENNReal.zero_ne_top

/-- Cubing the previous congruence lifts it by one factor of three. -/
private theorem dyadic_period (n : ℕ) : 2^(2 * 3^n) ≡ 1 [MOD 3^(n+1)] := by
  have h : ∃ b : ℕ, 2^(2 * 3^n) = 1 + 3 * 3^n * b := by
    induction n with
    | zero => exact ⟨1, rfl⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      rw [pow_succ 3, ← mul_assoc 2, pow_mul, hb]
      exact ⟨b + 3 * 3^n * b^2 + 3 * (3^n)^2 * b^3, by ring⟩
  obtain ⟨b, hb⟩ := h
  rw [hb, pow_succ']
  exact Nat.add_mul_mod_self_left _ _ _

/-- Cancelling successive terms in one period removes the geometric weights. -/
private theorem shift_sum {P : ℕ} (hP : 1 ≤ P) (f : ℕ → ℝ) (hf : f (P+1) = f 1) :
    2 * (∑ a ∈ Icc 1 P, (2 : ℝ)⁻¹ ^ a * f a) =
      (∑ a ∈ Icc 1 P, (2 : ℝ)⁻¹ ^ a * f (a+1)) + (1 - (2 : ℝ)⁻¹ ^ P) * f 1 := by
  let g := fun a => 2 * ((2 : ℝ)⁻¹ ^ a * f a)
  have ht : (∑ a ∈ Icc 1 P, (2 : ℝ)⁻¹ ^ a * f (a+1)) -
      2 * (∑ a ∈ Icc 1 P, (2 : ℝ)⁻¹ ^ a * f a) = g (P+1) - g 1 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_Icc_sub hP g]
    apply sum_congr rfl
    intro a _
    simp only [g, pow_succ]
    ring
  simp only [g, hf, pow_succ (2 : ℝ)⁻¹ P, pow_one] at ht
  linarith

/-- One application of the memoryless step, for every target residue. -/
theorem mass_step (n i : ℕ) :
    2 * mass3 (n+1) i = mass3 (n+1) (2*i % 3^(n+1)) +
      if (2*i % 3^(n+1)) % 3 = 1 then mass3 n ((2*i % 3^(n+1)) / 3) else 0 := by
  change 2 * mass3 (n+1) i = mass3 (n+1) (2*i % 3^(n+1)) + jump n (2*i % 3^(n+1))
  rw [mass_mod, jump_mod, mass_sum n i, mass_sum n (2*i)]
  let P := 2 * 3^n
  have hP : 0 < P := by unfold P; positivity
  have hq : 1 - (2 : ℝ)⁻¹ ^ P ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hP.ne').ne'
  have hf : jump n (2^(P+1) * i) = jump n (2^1 * i) := by
    apply jump_congr
    rw [pow_succ 2 P, pow_one]
    simpa only [one_mul] using ((dyadic_period n).mul_right 2).mul_right i
  have h := shift_sum hP (fun a => jump n (2^a * i)) hf
  simp only [pow_succ 2, mul_assoc, pow_zero, one_mul] at h
  rw [mul_left_comm, h, mul_add, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- The law is supported on units at every positive level. -/
theorem mass_zero (n i : ℕ) (hi : i % 3 = 0) : mass3 (n+1) i = 0 := by
  rw [mass_sum]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro a _
  have hd : (2^a * i) % 3 = 0 := by rw [Nat.mul_mod, hi, mul_zero, Nat.zero_mod]
  simp [jump, hd]

theorem mass_base (i : ℕ) : mass3 0 i = 1 := by
  have : Subsingleton (ZMod (3^0)) := ZMod.subsingleton_iff.mpr (pow_zero 3)
  have h := (syracZ 0).tsum_coe
  rw [tsum_eq_single (i : ZMod (3^0)) (fun j hj =>
    (hj (Subsingleton.elim _ _)).elim)] at h
  rw [mass3, h, ENNReal.toReal_one]

private theorem mass_first : mass3 1 1 = 1/3 ∧ mass3 1 2 = 2/3 := by
  have h₁ := mass_step 0 1
  have h₂ := mass_step 0 2
  norm_num [mass_base] at h₁ h₂
  constructor <;> linarith

/-- The means in the finite certificate are realized by the normalized
    probabilities of the iid geometric Syracuse series. -/
noncomputable def lawMeans : Means where
  R m i := (2:ℝ) * 3^m * mass3 (m+1) i
  nonneg m i _ := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  one := by norm_num [mass_first.1]
  two := by norm_num [mass_first.2]
  step m i _ := by
    unfold width
    rw [mul_left_comm, mass_step (m+1) i, mul_add, pow_succ]
    split <;> ring

end Syracuse
