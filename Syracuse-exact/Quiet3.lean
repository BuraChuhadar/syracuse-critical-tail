import Pull3
import Distinct3

open Finset
namespace Syracuse.Peak
noncomputable section

/-- Tilting by (4/3) to the sum of the letters costs at most six per letter. -/
private lemma tilted_full (D n : ℕ) :
    (∑ w ∈ full D n, amp w * (4/3:ℝ)^w.sum) ≤ 6^n := by
  have hm : (∑ e ∈ letters D, 3 * (2/3:ℝ)^e) ≤ 6 := by
    have h0 : (0:ℝ) ≤ 2/3 := by norm_num
    have h1 : (2/3:ℝ) < 1 := by norm_num
    have h := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (insert 0 (letters D))
      (fun i _ => pow_nonneg h0 i)
    rw [sum_insert (by simp [letters]), pow_zero, tsum_geometric_of_lt_one h0 h1] at h
    rw [← mul_sum]
    linarith
  have he (e : ℕ) (w : Word) : amp (e::w) * (4/3:ℝ)^(e::w).sum =
      (3 * (2/3:ℝ)^e) * (amp w * (4/3:ℝ)^w.sum) := by
    have ht : (2/3:ℝ)^e = (4/3:ℝ)^e / 2^e := by rw [← div_pow]; norm_num
    rw [amp_cons, List.sum_cons, pow_add, alpha, ht]
    ring
  induction n with
  | zero => simp [full, amp]
  | succ n ih =>
    rw [full, sum_grow]
    simp_rw [he, ← mul_sum]
    rw [← sum_mul, pow_succ']
    exact mul_le_mul hm ih (sum_nonneg fun w _ =>
      mul_nonneg (amp_pos w).le (by positivity)) (by norm_num)

/-- Words with total exponent greater than 8n have bounded total amplitude. -/
private lemma long_sum {D n : ℕ} {S : Finset Word} (hs : S ⊆ full D n)
    (hd : ∀ w ∈ S, 8*n < w.sum) : (∑ w ∈ S, amp w) ≤ 1 := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (4/3:ℝ)^(8*n))).mp
  rw [sum_mul, one_mul]
  calc
    _ ≤ ∑ w ∈ S, amp w * (4/3:ℝ)^w.sum := by
      exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (hd w hw).le) (amp_pos w).le
    _ ≤ ∑ w ∈ full D n, amp w * (4/3:ℝ)^w.sum :=
      sum_le_sum_of_subset_of_nonneg hs fun w _ _ => mul_nonneg (amp_pos w).le (by positivity)
    _ ≤ 6^n := tilted_full D n
    _ ≤ (4/3:ℝ)^(8*n) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

/-- Remove the largest reversed coordinate. Every other coordinate is
at least one smaller, and all coordinates are nonnegative. -/
private lemma spaced_count (S : Finset Word)
    (hs : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 1 ≤ |rev v - rev w|) (hn : S.Nonempty) :
    ∃ w ∈ S, (S.card : ℝ) ≤ 1 + rev w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨v, hv, hm⟩ := S.exists_max_image rev hn
    have hc : ((S.erase v).card : ℝ) ≤ rev v := by
      rcases (S.erase v).eq_empty_or_nonempty with he | he
      · simpa [he] using rev_nn v
      obtain ⟨w, hw, hl⟩ := ih (S.erase v) (erase_ssubset hv)
        (fun i hi j hj => hs i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) he
      obtain ⟨hwv, hwS⟩ := mem_erase.mp hw
      have ht := hs v hv w hwS hwv.symm
      rw [abs_of_nonneg (sub_nonneg.mpr (hm w hwS))] at ht
      linarith only [ht, hl]
    have eq : (S.card : ℝ) = ((S.erase v).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hv).symm
    exact ⟨v, hv, by linarith only [eq, hc]⟩

/-- At a fixed exponent, every active word has the same amplitude and
the same numerator residue. Unit spacing then bounds the total weight. -/
private lemma quiet_level {D n d : ℕ} {h : Field3} {x : Tri} {S : Finset Word}
    (hq : ∀ w ∈ S, w ∈ quiet D n 1) (ha : ∀ w ∈ S, pull w h x ≠ 0)
    (hd : ∀ w ∈ S, w.sum = d) : (∑ w ∈ S, amp w) ≤ n + (1:ℝ) := by
  rcases S.eq_empty_or_nonempty with he | hn
  · rw [he, sum_empty]
    positivity
  have hf (w) (hw : w ∈ S) := quiet_sub (hq w hw)
  have hr (w) (hw : w ∈ S) : (2:ZMod (3^n))^d * red n x = num w := by
    have h' := pull_support w h x (ha w hw)
    rw [len (hf w hw), hd w hw] at h'
    exact h'
  obtain ⟨v, hv, hc⟩ := spaced_count S (fun u hu w hw hne =>
    separated (hf u hu) (hf w hw) ((hd u hu).trans (hd w hw).symm) hne
      ((hr u hu).symm.trans (hr w hw))) hn
  have eq (w) (hw : w ∈ S) : amp w = amp v := by
    rw [amp, amp, len (hf w hw), len (hf v hv), hd w hw, hd v hv]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
  obtain ⟨hu, hb⟩ := quiet_bounds le_rfl (hq v hv)
  exact (mul_le_mul_of_nonneg_right hc (amp_pos v).le).trans (by linarith only [hu, hb])

private lemma active_mass {D n : ℕ} {h : Field3} {x : Tri} {S : Finset Word}
    (hq : ∀ w ∈ S, w ∈ quiet D n 1) (ha : ∀ w ∈ S, pull w h x ≠ 0) :
    (∑ w ∈ S, amp w) ≤ (8*(n:ℝ)+1)*(n+1)+1 := by
  classical
  let P := fun w : Word => w.sum ≤ 8*n
  have big : (∑ w ∈ S with ¬ P w, amp w) ≤ 1 := by
    refine long_sum (D := D) (n := n) ?_ ?_
    · intro w hw
      exact quiet_sub (hq w (mem_filter.mp hw).1)
    · intro w hw
      exact lt_of_not_ge (mem_filter.mp hw).2
  have small : (∑ w ∈ S with P w, amp w) ≤ (8*(n:ℝ)+1)*(n+1) := by
    have hm : ∀ w ∈ S.filter P, w.sum ∈ range (8*n+1) :=
      fun w hw => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hw).2)
    rw [← sum_fiberwise_of_maps_to hm amp]
    calc
      _ ≤ ∑ _d ∈ range (8*n+1), ((n:ℝ)+1) := by
        refine sum_le_sum fun d _ => quiet_level (D := D) (d := d) (h := h) (x := x) ?_ ?_ ?_
        · exact fun w hw => hq w (mem_filter.mp (mem_filter.mp hw).1).1
        · exact fun w hw => ha w (mem_filter.mp (mem_filter.mp hw).1).1
        · exact fun w hw => (mem_filter.mp hw).2
      _ = _ := by simp [nsmul_eq_mul, mul_add]
  rw [← sum_filter_add_sum_filter_not S P amp]
  exact add_le_add small big

/-- A quadratic bound independent of the letter cutoff and the point. -/
theorem quiet_sup : ∃ C : ℝ, 0 < C ∧ ∀ D n : ℕ, ∀ h : Field3, (∀ x, |h x| ≤ 4) →
    ∀ x, |out (quiet D n 1) h x| ≤ C * ((n:ℝ)+1)^2 := by
  refine ⟨32, by norm_num, ?_⟩
  intro D n h hh x
  classical
  let S := (quiet D n 1).filter (fun w => pull w h x ≠ 0)
  have hq : ∀ w ∈ S, w ∈ quiet D n 1 := fun _ hw => (mem_filter.mp hw).1
  have ha : ∀ w ∈ S, pull w h x ≠ 0 := fun _ hw => (mem_filter.mp hw).2
  have eq : out (quiet D n 1) h x = ∑ w ∈ S, amp w * pull w h x := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro w hw hn
    have hz : pull w h x = 0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨hw,hne⟩)
    rw [hz,mul_zero]
  rw [eq]
  calc
    _ ≤ ∑ w ∈ S, amp w * 4 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
      rw [abs_mul, abs_of_pos (amp_pos w)]
      apply mul_le_mul_of_nonneg_left _ (amp_pos w).le
      rcases pull_range w x with hz | ⟨y, hy⟩
      · rw [hz h, abs_zero]
        norm_num
      rw [hy h]
      exact hh y
    _ = (∑ w ∈ S, amp w) * 4 := (sum_mul _ _ _).symm
    _ ≤ ((8*(n:ℝ)+1)*(n+1)+1)*4 :=
      mul_le_mul_of_nonneg_right (active_mass hq ha) (by norm_num)
    _ ≤ 32*((n:ℝ)+1)^2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]

#print axioms quiet_sup

end
end Syracuse.Peak
