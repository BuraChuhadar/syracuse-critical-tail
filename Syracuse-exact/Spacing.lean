import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace Syracuse

/-- Removing the largest value leaves m entries and hence forces the
removed value to be at least m. Its energy covers the cubic increment. -/
private lemma spaced_moment {ι : Type*} [DecidableEq ι] (T : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ T, 0 ≤ v i)
    (hs : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |v i - v j|) :
    (T.Nonempty → ∃ i ∈ T, (T.card : ℝ) ≤ 1 + v i) ∧
    (T.card : ℝ)^3 ≤ 4 * ∑ i ∈ T, (1 + (v i)^2) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he | hn
    · simp [he]
    obtain ⟨i, hi, hmax⟩ := T.exists_max_image v hn
    obtain ⟨hsize, hsum⟩ := ih (T.erase i) (erase_ssubset hi)
      (fun j hj => hv j (mem_of_mem_erase hj))
      (fun j hj k hk => hs j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    have hm : ((T.erase i).card : ℝ) ≤ v i := by
      rcases (T.erase i).eq_empty_or_nonempty with he' | hn'
      · simpa [he'] using hv i hi
      obtain ⟨j, hj, hj'⟩ := hsize hn'
      obtain ⟨hji, hjT⟩ := mem_erase.mp hj
      have hsep := hs i hi j hjT (Ne.symm hji)
      rw [abs_of_nonneg (sub_nonneg.mpr (hmax j hjT))] at hsep
      linarith only [hsep, hj']
    have hc : (T.card : ℝ) = ((T.erase i).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hi).symm
    rw [hc, ← add_sum_erase T _ hi]
    constructor
    · exact fun _ => ⟨i, hi, by linarith only [hm]⟩
    · have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
      linarith only [hsum, hsq, sq_nonneg (((T.erase i).card : ℝ) - 3/2)]

private lemma level_weight_sum (D : Finset ℕ) (a : ℕ) (ha : ∀ k ∈ D, a ≤ k) :
    (∑ k ∈ D, (3/4 : ℝ)^(k-a)) ≤ 4 := by
  have hinj : Set.InjOn (fun k => k - a) (D : Set ℕ) := by
    intro i hi j hj h
    change i - a = j - a at h
    have hi' := ha i hi
    have hj' := ha j hj
    omega
  have h₀ : (0:ℝ) ≤ 3/4 := by norm_num
  have h₁ : (3/4:ℝ) < 1 := by norm_num
  have h := (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum (D.image (fun k => k-a))
    (fun n _ => pow_nonneg h₀ n)
  rw [sum_image hinj, tsum_geometric_of_lt_one h₀ h₁] at h
  exact h.trans (by norm_num)

/-- For small multiplicity the geometric weight alone suffices. For large
multiplicity the cubic estimate controls the square of the level sum. -/
private lemma level_energy {m w q M C : ℝ}
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hq : 0 ≤ q) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hb : w ≤ M * q^2) (hc : m^3 ≤ 4 * C) :
    (m*w)^2 ≤ q * (4 * (w^2 * C) + q * M^2) := by
  rcases le_total 1 (m*q) with h | h
  · calc
      (m*w)^2 ≤ (m*q) * (m*w)^2 := le_mul_of_one_le_left (sq_nonneg _) h
      _ = q * (w^2 * m^3) := by ring
      _ ≤ q * (4 * (w^2 * C) + q * M^2) := by
        apply mul_le_mul_of_nonneg_left _ hq
        linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg w), mul_nonneg hq (sq_nonneg M)]
  · have hmw : m*w ≤ q*M := calc
      m*w ≤ m * (M * q^2) := mul_le_mul_of_nonneg_left hb hm
      _ = (m*q) * (q*M) := by ring
      _ ≤ q*M := mul_le_of_le_one_left (mul_nonneg hq hM) h
    calc
      (m*w)^2 ≤ (q*M)^2 := pow_le_pow_left₀ (mul_nonneg hm hw) hmw 2
      _ ≤ q * (4 * (w^2 * C) + q * M^2) := by
        linarith only [mul_nonneg hq (mul_nonneg (sq_nonneg w) hC)]

private lemma level_weight {a k : ℕ} (hak : a ≤ k) {A : ℝ} (hA : 0 < A) :
    A / 2^k ≤ A / 2^a * ((3/4:ℝ)^(k-a))^2 := by
  calc
    A / 2^k = A / 2^a * (1/2)^(k-a) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_of_le hak]
    _ ≤ A / 2^a * ((3/4:ℝ)^(k-a))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Unit separation within each level bounds the squared total weight
by the weighted quadratic moment, uniformly over the number of levels. -/
theorem spacing_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [DecidableEq ι] (S : Finset ι)
      (d : ι → ℕ) (v : ι → ℝ) (A : ℝ), 0 < A →
      (∀ i ∈ S, 0 ≤ v i) →
      (∀ i ∈ S, ∀ j ∈ S, d i = d j → i ≠ j → 1 ≤ |v i - v j|) →
      (∑ i ∈ S, A / 2^(d i))^2 ≤
        K * ∑ i ∈ S, (A / 2^(d i))^2 * (1 + (v i)^2) := by
  refine ⟨32, by norm_num, ?_⟩
  intro ι inst S d v A hA hv hs
  rcases S.eq_empty_or_nonempty with he | hn
  · simp [he]
  obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image d hn
  let a := d i₀
  let D := S.image d
  let T := fun k => S.filter (fun i => d i = k)
  let m := fun k => ((T k).card : ℝ)
  let w := fun k : ℕ => A / 2^k
  let M := w a
  let q := fun k : ℕ => (3/4:ℝ)^(k-a)
  let e := fun i => w (d i)^2 * (1 + (v i)^2)
  let E := fun k => ∑ i ∈ T k, e i
  have ha (k : ℕ) (hk : k ∈ D) : a ≤ k := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact hmin i hi
  have him : ∀ i ∈ S, d i ∈ D := fun i hi => mem_image_of_mem d hi
  have hq (k : ℕ) : 0 ≤ q k := by unfold q; positivity
  have hw (k : ℕ) : 0 ≤ w k := by unfold w; positivity
  have he (i : ι) : 0 ≤ e i := by unfold e; positivity
  have hE (k : ℕ) : 0 ≤ E k := sum_nonneg fun i _ => he i
  have hsumE : (∑ k ∈ D, E k) = ∑ i ∈ S, e i := sum_fiberwise_of_maps_to him e
  have hsumw : (∑ k ∈ D, m k * w k) = ∑ i ∈ S, w (d i) := by
    simpa only [sum_const, nsmul_eq_mul, m, T] using (sum_fiberwise_of_maps_to' him w)
  have hb : M^2 ≤ ∑ i ∈ S, e i := by
    refine le_trans ?_ (single_le_sum (fun i _ => he i) hi₀)
    exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have hcs : (∑ k ∈ D, m k * w k)^2 ≤
      (∑ k ∈ D, q k) * ∑ k ∈ D, (4 * E k + q k * M^2) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul D (fun k _ => hq k)
      (fun k _ => add_nonneg (mul_nonneg (by norm_num) (hE k)) (mul_nonneg (hq k) (sq_nonneg M)))
    intro k hk
    have heq : E k = w k^2 * ∑ i ∈ T k, (1 + (v i)^2) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      unfold e
      rw [(mem_filter.mp hi).2]
    rw [heq]
    apply level_energy (Nat.cast_nonneg _) (hw k) (hq k) (hw a)
      (sum_nonneg fun i _ => by positivity) (level_weight (ha k hk) hA)
    refine (spaced_moment (T k) v (fun i hi => hv i (mem_filter.mp hi).1) ?_).2
    intro i hi j hj
    obtain ⟨hiS, hi'⟩ := mem_filter.mp hi
    obtain ⟨hjS, hj'⟩ := mem_filter.mp hj
    exact hs i hiS j hjS (hi'.trans hj'.symm)
  have hq' : (∑ k ∈ D, q k) ≤ 4 := level_weight_sum D a ha
  rw [hsumw, sum_add_distrib, ← mul_sum, ← sum_mul, hsumE] at hcs
  refine hcs.trans ?_
  change (∑ k ∈ D, q k) * (4 * ∑ i ∈ S, e i + (∑ k ∈ D, q k) * M^2) ≤
    32 * ∑ i ∈ S, e i
  have he' : 0 ≤ ∑ i ∈ S, e i := sum_nonneg fun i _ => he i
  have hq₀ : 0 ≤ ∑ k ∈ D, q k := sum_nonneg fun k _ => hq k
  calc
    _ ≤ 4 * (4 * ∑ i ∈ S, e i + 4 * M^2) := by
      exact mul_le_mul hq'
        (add_le_add_right (mul_le_mul_of_nonneg_right hq' (sq_nonneg M)) _)
        (by positivity) (by norm_num)
    _ ≤ _ := by linarith only [hb]

#print axioms spacing_energy

end Syracuse

