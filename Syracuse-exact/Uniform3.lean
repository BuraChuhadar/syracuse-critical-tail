import Cutdown3
import Quiet3

open MeasureTheory Finset Filter
namespace Syracuse.Peak
noncomputable section

def piece (D n j : ℕ) := out (peak D (n-j) 1) (quietPart D j 1)
lemma nice_piece (D n j : ℕ) : Nice (piece D n j) := (nice_quiet D j 1).out _

lemma block_sum (D n : ℕ) : block D n = fun x => ∑ j ∈ range (n+1), piece D n j x := by
  funext x
  rw [block,decomposition D n 1,sum_range_succ,add_comm]
  have hz : piece D n n x = quietPart D n 1 x := by
    simp only [piece,Nat.sub_self,peak,le_refl,ite_true,out,sum_singleton,amp,
      List.length_nil,List.sum_nil,pow_zero,div_one,one_mul,pull]
  rw [hz]
  rfl

theorem uniform_aux
    (mix : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ᶠ D : ℕ in atTop, l1 (block D n) ≤ rate K n)
    (growth : ∃ K : ℝ, 0 < K ∧ ∀ D m : ℕ, ∀ h : Field3, Nice h → ∀ M : ℝ, 0 ≤ M →
      (∀ x, |h x| ≤ M) → sq (out (peak D m 1) h) ≤ K * M * l1 h)
    (weight : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ f : ℕ → Field3, (∀ j, Nice (f j)) →
      ∀ C : ℝ, 0 < C → (∀ j ∈ range (n+1), sq (f j) ≤ C / ((j:ℝ)+1)^6) →
      sq (fun x => ∑ j ∈ range (n+1), f j x) ≤ K * C) :
    ∃ C : ℝ, ∀ n : ℕ, (∫ x, (dens3 (n+1) x - dens3 n x)^2 ∂H) ≤ C := by
  obtain ⟨K,hK,hbase⟩ := mix
  obtain ⟨A,hA,hgrowth⟩ := growth
  obtain ⟨B,hB,hweight⟩ := weight
  obtain ⟨M,hM,hm⟩ := quiet_sup
  let C := 2*A*M*K
  have hp : 0 < C := by unfold C; positivity
  refine ⟨2 * (B*C) + 2,fun n => ?_⟩
  have allq : ∀ᶠ D : ℕ in atTop, ∀ j ∈ range (n+1), l1 (quietPart D j 1) ≤ 2 * rate K j :=
    (eventually_all_finset _).mpr fun j _ => quiet_l1 hK hbase j
  obtain ⟨D,hq,herr⟩ := (allq.and (block_approx n 1 one_pos)).exists
  have hb : sq (block D n) ≤ B*C := by
    rw [block_sum]
    apply hweight n (piece D n) (nice_piece D n) C hp
    intro j hj
    have p := hgrowth D (n-j) _ (nice_quiet D j 1) _ (by positivity : 0 ≤ M*((j:ℝ)+1)^2)
      (hm D j (jump 0) jump0)
    refine p.trans ((mul_le_mul_of_nonneg_left (hq j hj) (by positivity)).trans ?_)
    have l : ((j:ℝ)+1)^8 ≤ ((j:ℝ)+2000)^8 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have d := div_le_div_of_nonneg_left hK.le (by positivity) l
    unfold rate C
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ A * (M*((j:ℝ)+1)^2))).trans ?_
    exact le_of_eq (by field_simp)
  have hi := (nice_block D n).square.const_mul (2:ℝ)
  have hle : sq (jump n) ≤ ∫ x, 2*(block D n x)^2 + 2 ∂H := by
    apply integral_mono (nice_jump n).square (hi.add (integrable_const _))
    intro x
    have a := sq_le_sq.mpr (show |block D n x - jump n x| ≤ |(1:ℝ)| by simpa using herr x)
    change (jump n x)^2 ≤ 2*(block D n x)^2 + 2
    nlinarith [sq_nonneg (2*block D n x-jump n x)]
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at hle
  change sq (jump n) ≤ _
  unfold sq at *
  linarith

#print axioms uniform_aux
end
end Syracuse.Peak
