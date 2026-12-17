import Operator3

open MeasureTheory Finset Filter
namespace Syracuse.Peak
noncomputable section

def jump (n : ℕ) (x : Tri) := dens3 (n+1) x - dens3 n x
def block (D n : ℕ) := out (full D n) (jump 0)

lemma dens_bound (n : ℕ) (x : Tri) : |dens3 n x| ≤ 3^n := by
  have h := (TaoCollatz.syracZ n).coe_le_one (red n x)
  unfold dens3
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (by
    simpa using ENNReal.toReal_mono (by simp) h)

lemma nice_dens (n : ℕ) : Nice (dens3 n) := by
  exact ⟨(measurable_of_countable (fun i : ZMod (3^n) =>
    (3:ℝ)^n * ((TaoCollatz.syracZ n) i).toReal)).comp (red_meas n), _, dens_bound n⟩

lemma nice_jump (n : ℕ) : Nice (jump n) := (nice_dens (n+1)).sub (nice_dens n)
lemma nice_block (D n : ℕ) : Nice (block D n) := (nice_jump 0).out _
lemma jump0 (x : Tri) : |jump 0 x| ≤ 4 :=
  (abs_sub _ _).trans ((add_le_add (dens_bound 1 x) (dens_bound 0 x)).trans (by norm_num))

lemma pop (n : ℕ) (x : Tri) : push (dens3 n) x = fN n x := by
  by_cases hh : red 1 x = 1
  · obtain ⟨y,hy⟩ := (shift_iff _).mpr hh
    unfold shift at hy
    rw [← hy, push_shift, shiftN]
    simp only [rN,mass3,dens3,ZMod.natCast_zmod_val]
    ring
  rw [push_off _ hh,fN_off n x hh]

lemma dens_step (n : ℕ) (x : Tri) :
    dens3 (n+1) x = 3/2 * push (dens3 n) (2*x) + 1/2 * dens3 (n+1) (2*x) := by
  have k (y : Tri) : dens3 (n+1) y = 3/2 * rN (n+1) y := by
    simp only [rN,mass3,dens3,ZMod.natCast_zmod_val]
    ring
  rw [pop,k,splitN,k]
  ring

lemma jump_step (n : ℕ) (x : Tri) :
    jump (n+1) x = 3/2 * push (jump n) (2*x) + 1/2 * jump (n+1) (2*x) := by
  have d : push (jump n) (2*x) = push (dens3 (n+1)) (2*x) - push (dens3 n) (2*x) := by
    rw [← show (2:Tri)^1*x = 2*x by ring]
    change pull [1] (jump n) x = pull [1] (dens3 (n+1)) x - pull [1] (dens3 n) x
    rcases pull_range [1] x with z|⟨y,z⟩ <;> simp [z,jump]
  rw [d]
  unfold jump
  linear_combination dens_step (n+1) x - dens_step n x

lemma expansion (D n : ℕ) (x : Tri) :
    jump (n+1) x = (∑ e ∈ letters D, branch e (jump n) x) +
      (1/2:ℝ)^D * jump (n+1) (2^D*x) := by
  induction D with
  | zero => simp [letters]
  | succ D ih =>
    rw [ih,jump_step n (2^D*x),letters,letters,sum_Icc_succ_top (by omega : 1 ≤ D+1)]
    unfold branch alpha
    rw [pow_succ' (2:Tri),mul_assoc (2:Tri),pow_succ (1/2:ℝ),pow_succ (2:ℝ),div_pow,one_pow]
    ring

lemma block_succ (D n : ℕ) (x : Tri) :
    block D (n+1) x = ∑ e ∈ letters D, branch e (block D n) x := by
  rw [block,full,out_grow]; rfl

lemma alpha_sum (D : ℕ) : (∑ e ∈ letters D, alpha e) ≤ 3 := by
  suffices (∑ e ∈ letters D, alpha e) = 3-3/2^D by rw [this]; exact sub_le_self _ (by positivity)
  induction D with
  | zero => simp [letters]
  | succ D ih =>
    unfold letters at *
    rw [sum_Icc_succ_top (by omega : 1 ≤ D+1),ih,alpha,pow_succ]
    ring

/-- The finite alphabet need only approximate one fixed level at a time. -/
theorem block_approx (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ x, |block D n x - jump n x| ≤ ε := by
  induction n generalizing ε with
  | zero =>
    filter_upwards with D x
    simp [block,full,out,amp,pull,he.le]
  | succ n ih =>
    obtain ⟨C,hC⟩ := (nice_jump (n+1)).2
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_const C
    rw [zero_mul] at hh
    filter_upwards [ih (ε/6) (by positivity),hh.eventually (gt_mem_nhds (by linarith : 0 < ε/2))] with D hd hc x
    rw [block_succ,expansion D n x,← sub_sub,← sum_sub_distrib]
    apply (abs_sub _ _).trans
    have k : (∑ e ∈ letters D, |branch e (block D n) x - branch e (jump n) x|) ≤ 3*(ε/6) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (alpha_sum D) (by positivity : 0 ≤ ε/6))
      rw [sum_mul]
      apply sum_le_sum
      intro e _
      rw [branch_sub,branch_single,abs_mul,abs_of_pos (alpha_pos e)]
      apply mul_le_mul_of_nonneg_left _ (alpha_pos _).le
      rcases pull_range [e] x with z|⟨y,z⟩
      · rw [z,abs_zero]; positivity
      rw [z]; exact hd y
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^D)]
    have p := (abs_sum_le_sum_abs _ _).trans k
    have q := mul_le_mul_of_nonneg_left (hC ((2:Tri)^D * x)) (by positivity : 0 ≤ (1/2:ℝ)^D)
    linarith

end
end Syracuse.Peak
