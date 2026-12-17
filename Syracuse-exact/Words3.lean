import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset
namespace Syracuse.Peak
noncomputable section
abbrev Word := List ℕ

def alpha (e : ℕ) : ℝ := 3 / 2^e
def prob (w : Word) : ℝ := 1 / 2^w.sum
def amp (w : Word) : ℝ := 3^w.length / 2^w.sum
def num : Word → ℕ
  | [] => 0
  | _ :: w => 2^w.sum + 3 * num w
def rev (w : Word) : ℝ := (num w : ℝ) / 3^w.length
def tilt (w : Word) : ℝ := (amp w)^2 / 3^w.length
def letters (D : ℕ) := Icc 1 D
def grow (D : ℕ) (s : ℕ → Finset Word) :=
  (letters D).biUnion fun e => (s e).image fun w => e :: w
def full (D : ℕ) : ℕ → Finset Word
 | 0 => {[]}
 | n+1 => grow D fun _ => full D n
def quiet (D : ℕ) : ℕ → ℝ → Finset Word
 | 0, _ => {[]}
 | n+1, b => grow D fun e => if alpha e < b then quiet D n (b / alpha e) else ∅
def peak (D : ℕ) : ℕ → ℝ → Finset Word
 | 0, b => if b ≤ 1 then {[]} else ∅
 | n+1, b => grow D fun e => peak D n (max 1 (b / alpha e))

lemma alpha_pos (e : ℕ) : 0 < alpha e := by unfold alpha; positivity
lemma amp_pos (w : Word) : 0 < amp w := by unfold amp; positivity
lemma rev_nn (w : Word) : 0 ≤ rev w := by unfold rev; positivity
lemma tilt_nn (w : Word) : 0 ≤ tilt w := by unfold tilt; positivity
lemma prob_nn (w : Word) : 0 ≤ prob w := by unfold prob; positivity

lemma amp_cons (e : ℕ) (w : Word) : amp (e::w) = alpha e * amp w := by
  simp only [amp, alpha,List.length_cons,List.sum_cons,pow_succ,pow_add]
  ring
lemma prob_cons (e : ℕ) (w : Word) : prob (e::w) = (1/2:ℝ)^e * prob w := by
  simp only [prob,List.sum_cons,pow_add,div_pow,one_pow]
  ring
lemma rev_cons (e : ℕ) (w : Word) : rev (e::w) = 1/(3*amp w) + rev w := by
  simp only [rev,amp,num,List.length_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,pow_succ]
  field_simp

lemma tilt_cons (e : ℕ) (w : Word) : tilt (e::w) = (3 * (1/4:ℝ)^e) * tilt w := by
  rw [tilt,amp_cons,List.length_cons,tilt,pow_succ,alpha,
    show (1:ℝ)/4 = (1/2)^2 by norm_num, ← pow_mul, mul_comm 2 e,pow_mul,div_pow,one_pow]
  ring
lemma tilt_eq (w : Word) : tilt w = prob w * amp w := by
  unfold tilt prob amp
  field_simp

lemma mem_grow {s : ℕ → Finset Word} {D : ℕ} {w : Word} :
    w ∈ grow D s ↔ ∃ e ∈ letters D, ∃ v ∈ s e, e :: v = w := by
  simp [grow]
lemma sum_grow (D : ℕ) (s : ℕ → Finset Word) (f : Word → ℝ) :
    ∑ w ∈ grow D s, f w = ∑ e ∈ letters D, ∑ v ∈ s e, f (e :: v) := by
  rw [grow,sum_biUnion]
  · refine sum_congr rfl fun e _ => sum_image ?_
    intro a _ b _ h
    exact (List.cons.inj h).2
  · intro e _ d _ h
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    obtain ⟨v,_,hv⟩ := mem_image.mp hy
    exact h (List.cons.inj hv).1.symm

variable {D n : ℕ} {w : Word} {b : ℝ}
lemma quiet_sub (hw : w ∈ quiet D n b) : w ∈ full D n := by
  induction n generalizing b w with
  | zero => exact hw
  | succ n ih =>
    rw [quiet,mem_grow] at hw
    obtain ⟨e,he,v,hv,rfl⟩ := hw
    rw [full,mem_grow]
    exact ⟨e,he,v,ih (b := b/alpha e) (by split at hv <;> simp_all),rfl⟩
lemma peak_sub (hw : w ∈ peak D n b) : w ∈ full D n := by
  induction n generalizing b w with
  | zero => simp only [peak] at hw; split at hw <;> simp_all [full]
  | succ n ih =>
    rw [peak,mem_grow] at hw
    obtain ⟨e,he,v,hv,rfl⟩ := hw
    rw [full,mem_grow]
    exact ⟨e,he,v,ih hv,rfl⟩
lemma len (hw : w ∈ full D n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [full] at hw; simp [hw]
  | succ n ih =>
    rw [full,mem_grow] at hw
    obtain ⟨e,_,v,hv,rfl⟩ := hw
    rw [List.length_cons,ih hv]

lemma peak_amp (hw : w ∈ peak D n b) : b ≤ amp w := by
  induction n generalizing w b with
  | zero =>
    simp only [peak] at hw
    split at hw
    · simp at hw; simp [amp, *]
    · simp at hw
  | succ n ih =>
    rw [peak,mem_grow] at hw
    obtain ⟨e,_,v,hv,rfl⟩ := hw
    rw [amp_cons,mul_comm]
    exact (div_le_iff₀ (alpha_pos e)).mp (le_trans (le_max_right _ _) (ih hv))

lemma peak_rev (hw : w ∈ peak D n b) : rev w ≤ n := by
  induction n generalizing w b with
  | zero =>
    have h := len (peak_sub hw)
    simp at h
    simp [h,rev,num]
  | succ n ih =>
    rw [peak,mem_grow] at hw
    obtain ⟨e,_,v,hv,rfl⟩ := hw
    have a : 1 ≤ amp v := le_trans (le_max_left _ _) (peak_amp hv)
    have z : 1/(3*amp v) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 3*amp v)).mpr (by linarith)
    rw [rev_cons,Nat.cast_succ]
    linarith [ih hv]

lemma quiet_bounds (hb : 1 ≤ b) (hw : w ∈ quiet D n b) :
    amp w ≤ b ∧ amp w * rev w ≤ n * b := by
  induction n generalizing b w with
  | zero => simp [quiet] at hw; simp [hw,amp,rev,num,hb]
  | succ n ih =>
    rw [quiet,mem_grow] at hw
    obtain ⟨e,_,v,hv,rfl⟩ := hw
    split at hv
    · rename_i a
      have p := alpha_pos e
      obtain ⟨h1,h2⟩ := ih ((one_le_div p).mpr a.le) hv
      rw [amp_cons, rev_cons, Nat.cast_succ]
      constructor
      · rw [mul_comm]; exact (le_div_iff₀ p).mp h1
      rw [← mul_div_assoc] at h2
      have k := (le_div_iff₀ p).mp h2
      have ap := amp_pos v
      rw [mul_add,show alpha e * amp v * (1 / (3 * amp v)) = alpha e / 3 by field_simp]
      linarith
    · simp at hv

end
end Syracuse.Peak
