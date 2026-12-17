import Cutdown3
import Mixing3
open MeasureTheory Finset Filter TaoCollatz
namespace Syracuse.Peak
noncomputable section

lemma l1_jump (n : ℕ) : l1 (jump n) = diff3 n := by
  simpa only [l1,jump,Real.norm_eq_abs] using dens3_gap n

lemma rate_diff : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, diff3 n < rate K n := by
  obtain ⟨C,hc,h⟩ := fine_scale_mixing 8 (by norm_num)
  let K := (C+|diff3 0|+1) * 2001^8
  refine ⟨K,by unfold K; positivity,fun n => ?_⟩
  rw [rate,lt_div_iff₀ (by positivity)]
  rcases eq_or_ne n 0 with rfl|hn
  · unfold K
    rw [Nat.cast_zero,zero_add]
    linarith [le_abs_self (diff3 0), abs_nonneg (diff3 0)]
  have h1 : 1 ≤ n := by omega
  have p : (1:ℝ) ≤ n := by exact_mod_cast h1
  have pn : (0:ℝ) < n := by linarith
  have a := h (n+1) n (Nat.le_succ n) h1
  rw [osc_syracZ_eq_l1_lift,Real.rpow_neg pn.le,
    show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv] at a
  have b : diff3 n ≤ C/(n:ℝ)^8 := a
  have d := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+2000)
    (by linarith : (n:ℝ)+2000 ≤ 2001*n) 8
  rw [mul_pow] at d
  have l : diff3 n * ((n:ℝ)+2000)^8 ≤ C/(n:ℝ)^8 * (2001^8 * (n:ℝ)^8) :=
    mul_le_mul b d (by positivity) (by positivity)
  rw [show C/(n:ℝ)^8 * (2001^8 * (n:ℝ)^8) = C * 2001^8 by field_simp] at l
  unfold K
  linarith [abs_nonneg (diff3 0)]

lemma block_decay : ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, ∀ᶠ D : ℕ in atTop, l1 (block D n) ≤ rate K n := by
  obtain ⟨K,hK,h⟩ := rate_diff
  refine ⟨K,hK,fun n => ?_⟩
  let ε := rate K n - diff3 n
  filter_upwards [block_approx n ε (sub_pos.mpr (h n))] with D hD
  have q : l1 (block D n) ≤ ∫ x, |jump n x| + ε ∂H := by
    apply integral_mono (nice_block D n).integrable.abs
      (Integrable.add (nice_jump n).integrable.abs (integrable_const ε))
    intro x
    have k := abs_add_le (block D n x - jump n x) (jump n x)
    rw [sub_add_cancel] at k
    exact k.trans ((add_le_add (hD x) le_rfl).trans_eq (add_comm _ _))
  rw [integral_add (nice_jump n).integrable.abs (integrable_const ε),integral_const,
    probReal_univ,one_smul,show (∫ x, |jump n x| ∂H) = diff3 n from l1_jump n] at q
  unfold ε at q
  linarith

#print axioms block_decay
end
end Syracuse.Peak
