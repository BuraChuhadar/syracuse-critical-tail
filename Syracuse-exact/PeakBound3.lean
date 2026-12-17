import Operator3
import Distinct3
import Tilt3
import Spacing

open MeasureTheory Finset

namespace Syracuse.Peak
noncomputable section

/-! A word of length m can contribute only on a single residue class
modulo 3^m. Within one class the spacing estimate applies level by level. -/

private def wordResidue (m : ℕ) (w : Word) : ZMod (3^m) :=
  ((2 : ZMod (3^m))^w.sum)⁻¹ * num w

private def residueClass (S : Finset Word) (m : ℕ) (r : ZMod (3^m)) :=
  S.filter fun w => wordResidue m w = r

private lemma two_unit (m d : ℕ) : IsUnit ((2 : ZMod (3^m))^d) := by
  apply IsUnit.pow
  simpa using (ZMod.isUnit_iff_coprime 2 (3^m)).mpr
    (Nat.Coprime.pow_right m (by decide : Nat.Coprime 2 3))

private lemma residue_num (m : ℕ) (w : Word) :
    (2 : ZMod (3^m))^w.sum * wordResidue m w = num w := by
  rw [wordResidue, ← mul_assoc, ZMod.mul_inv_of_unit _ (two_unit m _), one_mul]

private lemma residue_of_active {w : Word} {m : ℕ} (hl : w.length = m)
    {h : Field3} {x : Tri} (hx : pull w h x ≠ 0) : wordResidue m w = red m x := by
  have hp := pull_support w h x hx
  rw [hl] at hp
  rw [wordResidue, ← hp, ← mul_assoc, ZMod.inv_mul_of_unit _ (two_unit m _), one_mul]

private lemma split_square (S : Finset Word) (m : ℕ) (hl : ∀ w ∈ S, w.length = m)
    {h : Field3} (nh : Nice h) :
    sq (out S h) ≤ ∑ r : ZMod (3^m), sq (out (residueClass S m r) h) := by
  have hi (r : ZMod (3^m)) (_ : r ∈ univ) :
      Integrable (fun x => (out (residueClass S m r) h x)^2) H :=
    (nh.out _).square
  unfold sq
  rw [← integral_finsetSum univ hi]
  apply integral_mono (nh.out S).square (integrable_finsetSum univ hi)
  intro x
  have he : out S h x = out (residueClass S m (red m x)) h x := by
    symm
    unfold out residueClass
    refine sum_subset (filter_subset _ _) ?_
    intro w hw hw'
    have hzero : pull w h x = 0 := by
      by_contra hn
      exact hw' (mem_filter.mpr ⟨hw, residue_of_active (hl w hw) hn⟩)
    rw [hzero, mul_zero]
  change (out S h x)^2 ≤ ∑ r : ZMod (3^m), (out (residueClass S m r) h x)^2
  rw [he]
  exact single_le_sum (f := fun r => (out (residueClass S m r) h x)^2)
    (fun r _ => sq_nonneg _) (mem_univ _)

/-- The supremum of the sum controls one factor. Integrating the
other factor supplies a common 3^(-m) for all words of length m. -/
private lemma square_by_mass (S : Finset Word) (m : ℕ) (hl : ∀ w ∈ S, w.length = m)
    {h : Field3} (nh : Nice h) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, |h x| ≤ M) :
    sq (out S h) ≤ ((∑ w ∈ S, amp w)^2 / (3:ℝ)^m) * M * l1 h := by
  let U := fun x => ∑ w ∈ S, amp w * |pull w h x|
  have hi (w : Word) (_ : w ∈ S) :
      Integrable (fun x => amp w * |pull w h x|) H :=
    (nh.pull w).integrable.abs.const_mul _
  have iu : Integrable U H := integrable_finsetSum S hi
  have iU : (∫ x, U x ∂H) = (∑ w ∈ S, amp w) * (l1 h / (3:ℝ)^m) := by
    unfold U
    rw [integral_finsetSum S hi, sum_mul]
    refine sum_congr rfl fun w hw => ?_
    rw [integral_const_mul]
    change amp w * l1 (pull w h) = _
    rw [pull_l1 w nh.1, hl w hw]
  have point (x : Tri) : (out S h x)^2 ≤ ((∑ w ∈ S, amp w) * M) * U x := by
    have ha : |out S h x| ≤ U x := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
      rw [abs_mul, abs_of_pos (amp_pos w)]
    have hu : U x ≤ (∑ w ∈ S, amp w) * M := by
      rw [sum_mul]
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (amp_pos w).le
      rcases pull_range w x with hz | ⟨y, hy⟩
      · rw [hz h, abs_zero]; exact hM
      rw [hy h]
      exact hb y
    rw [← sq_abs, pow_two]
    exact mul_le_mul (ha.trans hu) ha (abs_nonneg _) ((abs_nonneg _).trans (ha.trans hu))
  unfold sq
  refine (integral_mono (nh.out S).square (iu.const_mul _) point).trans_eq ?_
  rw [integral_const_mul, iU]
  ring

private lemma residue_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ D m : ℕ, ∀ r : ZMod (3^m),
      (∑ w ∈ residueClass (peak D m 1) m r, amp w)^2 / (3:ℝ)^m ≤
        K * ∑ w ∈ residueClass (peak D m 1) m r, tilt w * (1 + (rev w)^2) := by
  obtain ⟨K, hK, hspace⟩ := spacing_energy
  refine ⟨K, hK, ?_⟩
  intro D m r
  let T := residueClass (peak D m 1) m r
  have hf (w : Word) (hw : w ∈ T) : w ∈ full D m := peak_sub (mem_filter.mp hw).1
  have hr (w : Word) (hw : w ∈ T) : (2 : ZMod (3^m))^w.sum * r = num w := by
    rw [← (mem_filter.mp hw).2, residue_num]
  have hs (v : Word) (hv : v ∈ T) (w : Word) (hw : w ∈ T) (hd : v.sum = w.sum)
      (hne : v ≠ w) : 1 ≤ |rev v - rev w| := by
    apply separated (hf v hv) (hf w hw) hd hne
    rw [← hr v hv, ← hr w hw, hd]
  have he := hspace T (fun w => w.sum) rev ((3:ℝ)^m) (by positivity)
    (fun w _ => rev_nn w) hs
  have hw (w : Word) (h : w ∈ T) : (3:ℝ)^m / 2^w.sum = amp w := by
    rw [amp, len (hf w h)]
  rw [sum_congr rfl hw] at he
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (3:ℝ)^m)).trans_eq ?_
  rw [mul_div_assoc, sum_div]
  congr 1
  refine sum_congr rfl fun w h => ?_
  rw [hw w h, tilt, len (hf w h)]
  ring

/-- Uniform square integral bound for the peak part of the transfer operator. -/
theorem peak_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ D m : ℕ, ∀ h : Field3, Nice h →
      ∀ M : ℝ, 0 ≤ M → (∀ x, |h x| ≤ M) →
      sq (out (peak D m 1) h) ≤ K * M * l1 h := by
  obtain ⟨K, hK, hr⟩ := residue_energy
  obtain ⟨C, hC, ht⟩ := peak_tilt_bound
  refine ⟨K*C, mul_pos hK hC, ?_⟩
  intro D m h nh M hM hb
  let S := peak D m 1
  let E := fun w : Word => tilt w * (1 + (rev w)^2)
  have hl (w : Word) (hw : w ∈ S) : w.length = m := len (peak_sub hw)
  have hl₁ : 0 ≤ l1 h := integral_nonneg fun _ => abs_nonneg _
  have hsum : (∑ r : ZMod (3^m), ∑ w ∈ residueClass S m r, E w) = ∑ w ∈ S, E w :=
    sum_fiberwise S (wordResidue m) E
  refine (split_square S m hl nh).trans ?_
  calc
    _ ≤ ∑ r : ZMod (3^m), K * (∑ w ∈ residueClass S m r, E w) * M * l1 h := by
      refine sum_le_sum fun r _ => ?_
      refine (square_by_mass (residueClass S m r) m
        (fun w hw => hl w (mem_filter.mp hw).1) nh hM hb).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hr D m r) hM) hl₁
    _ ≤ K*C*M*l1 h := by
      rw [← sum_mul, ← sum_mul, ← mul_sum, hsum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ht D m) hK.le) hM) hl₁

#print axioms peak_bound

end
end Syracuse.Peak

