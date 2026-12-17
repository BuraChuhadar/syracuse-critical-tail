import Law3
import Haar3

/-!
# Cylinder densities for the Syracuse law

The transfer equation splits each density into a translated branch and a
halved copy of itself after doubling. Both identities hold pointwise, with
no choice of almost-everywhere representatives.
-/

namespace Syracuse

/-- Density relative to three halves of additive Haar probability. -/
noncomputable def rN (n : ℕ) (x : Tri) : ℝ :=
  (2/3 : ℝ) * ((3:ℝ)^n * mass3 n (red n x).val)

/-- Density for the affine branch on the residue class one. -/
noncomputable def fN (n : ℕ) (w : Tri) : ℝ :=
  if (red (n+1) w).val % 3 = 1 then
    (3:ℝ)^n * mass3 n ((red (n+1) w).val / 3) else 0

/-- Reducing representatives commutes with passage to a coarser quotient. -/
theorem red_val_mod {m n : ℕ} (h : m ≤ n) (x : Tri) :
    (red n x).val % 3^m = (red m x).val := by
  have e := red_cast h x
  rw [← ZMod.natCast_zmod_val (red n x), map_natCast] at e
  rw [← ZMod.val_natCast, e]

private theorem double_val (n : ℕ) (x : Tri) :
    (red n (2*x)).val = 2 * (red n x).val % 3^n := by
  rw [← ZMod.val_natCast]
  simp only [map_mul, map_ofNat, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]

theorem splitN (n : ℕ) (x : Tri) :
    rN (n+1) x = fN n (2*x) + 1/2 * rN (n+1) (2*x) := by
  have h := mass_step n (red (n+1) x).val
  unfold rN fN
  rw [double_val, pow_succ (3:ℝ) n]
  split_ifs at h ⊢ <;> linear_combination (3:ℝ)^n * h

theorem shiftN (n : ℕ) (x : Tri) : fN n (3*x+1) = 3/2 * rN n x := by
  have e : (red (n+1) (3*x+1)).val = (3 * (red (n+1) x).val + 1) % 3^(n+1) := by
    rw [← ZMod.val_natCast]
    simp only [map_add, map_mul, map_ofNat, map_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [fN, e, rN, ← red_val_mod (Nat.le_succ n) x]
  generalize (red (n+1) x).val = k
  rw [pow_succ' (3:ℕ) n, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
    Nat.mod_mul_right_div_self, ite_eq_left (by omega),
    show (3*k + 1) / 3 = k by omega]
  ring

theorem rN_zero (n : ℕ) (x : Tri) (hx : (red 1 x).val = 0) : rN (n+1) x = 0 := by
  have e := red_val_mod (show 1 ≤ n+1 by omega) x
  rw [hx] at e
  rw [rN, mass_zero n _ e, mul_zero, mul_zero]

/-- At levels with two or more ternary digits the affine branch can only
    lie above residues four and seven modulo nine. -/
theorem fN_support (n : ℕ) (w : Tri)
    (hw : (red 2 w).val ≠ 4 ∧ (red 2 w).val ≠ 7) : fN (n+1) w = 0 := by
  have e := red_val_mod (show 2 ≤ n+1+1 by omega) w
  unfold fN
  split
  · rw [mass_zero n _ (by omega), mul_zero]
  · rfl

theorem fN_off (n : ℕ) (w : Tri) (hw : red 1 w ≠ 1) : fN n w = 0 := by
  have e := red_val_mod (show 1 ≤ n+1 by omega) w
  change (red (n+1) w).val % 3 = (red 1 w).val at e
  rw [fN, e, ite_eq_right]
  intro h
  apply hw
  rw [← ZMod.natCast_zmod_val (red 1 w), h, Nat.cast_one]

end Syracuse
