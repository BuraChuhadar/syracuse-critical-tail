import Pull3

open MeasureTheory Finset Filter
namespace Syracuse.Peak
noncomputable section

def Nice (h : Field3) := Measurable h ∧ ∃ M : ℝ, ∀ x, |h x| ≤ M
def l1 (h : Field3) := ∫ x, |h x| ∂H
def sq (h : Field3) := ∫ x, (h x)^2 ∂H

variable {h g : Field3}
lemma Nice.integrable (a : Nice h) : Integrable h H := by
  obtain ⟨m,C,b⟩ := a
  exact (integrable_const C).mono' m.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact b x)

lemma Nice.square (a : Nice h) : Integrable (fun x => (h x)^2) H := by
  obtain ⟨m,C,b⟩ := a
  apply (integrable_const (C^2)).mono' (m.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [abs_le.mp (b x), abs_nonneg (h x), b x, sq_abs (h x)]

lemma Nice.sub (a : Nice h) (b : Nice g) : Nice (fun x => h x - g x) := by
  obtain ⟨m,C,u⟩ := a
  obtain ⟨f,D,v⟩ := b
  exact ⟨m.sub f,C+D,fun x => (abs_sub _ _).trans (add_le_add (u x) (v x))⟩

lemma Nice.pull (a : Nice h) (w : Word) : Nice (Peak.pull w h) := by
  obtain ⟨m,C,b⟩ := a
  refine ⟨pull_meas w m,C,fun x => ?_⟩
  rcases pull_range w x with z|⟨y,z⟩
  · rw [z h,abs_zero]; exact (abs_nonneg _).trans (b x)
  rw [z h]; exact b y

lemma Nice.out (a : Nice h) (s : Finset Word) : Nice (Peak.out s h) := by
  obtain ⟨m,C,b⟩ := a
  refine ⟨out_meas s m,∑ w ∈ s, amp w * C,fun x => ?_⟩
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun w _ => ?_
  rw [abs_mul,abs_of_pos (amp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (amp_pos _).le
  rcases pull_range w x with z|⟨y,z⟩
  · rw [z h,abs_zero]; exact (abs_nonneg _).trans (b x)
  rw [z h]; exact b y

lemma branch_single (e : ℕ) (h : Field3) (x : Tri) :
    branch e h x = alpha e * pull [e] h x := rfl

lemma Nice.branch (a : Nice h) (e : ℕ) : Nice (Peak.branch e h) := by
  obtain ⟨m,C,b⟩ := a.pull [e]
  refine ⟨measurable_const.mul m,alpha e * C,fun x => ?_⟩
  rw [branch_single, abs_mul,abs_of_pos (alpha_pos _)]
  exact mul_le_mul_of_nonneg_left (b x) (alpha_pos _).le

lemma pull_l1 (w : Word) (m : Measurable h) :
    l1 (pull w h) = l1 h / 3^w.length := by
  rw [l1,l1,← pull_int w (show Measurable (fun x => |h x|) by simpa only [Real.norm_eq_abs] using m.norm)]
  apply integral_congr_ae
  filter_upwards with x
  rcases pull_range w x with z|⟨y,z⟩
  · rw [z,z,abs_zero]
  rw [z,z]

lemma branch_l1 (e : ℕ) (m : Measurable h) : l1 (branch e h) = (1/2:ℝ)^e * l1 h := by
  have k := pull_l1 [e] m
  unfold l1 at *
  simp only [branch_single,abs_mul,abs_of_pos (alpha_pos _),integral_const_mul,k]
  simp only [List.length_cons,List.length_nil,alpha,div_pow,one_pow]
  ring

lemma branch_sub (e : ℕ) (h g : Field3) (x : Tri) :
    branch e h x - branch e g x = branch e (fun z => h z - g z) x := by
  simp only [branch_single]
  rcases pull_range [e] x with z|⟨y,z⟩ <;> simp only [z] <;> ring

lemma branch_add (e : ℕ) (h g : Field3) (x : Tri) :
    branch e (fun z => h z + g z) x = branch e h x + branch e g x := by
  simp only [branch_single]
  rcases pull_range [e] x with z|⟨y,z⟩ <;> simp only [z] <;> ring

lemma branch_sum (e : ℕ) (s : Finset ℕ) (f : ℕ → Field3) (x : Tri) :
    branch e (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, branch e (f i) x := by
  simp only [branch_single]
  rcases pull_range [e] x with z|⟨y,z⟩ <;> simp only [z, mul_zero, sum_const_zero, mul_sum]

theorem decomposition (D n : ℕ) (b : ℝ) (h : Field3) (x : Tri) :
    out (full D n) h x = out (quiet D n b) h x +
      ∑ j ∈ range n, out (peak D (n-j) b) (out (quiet D j 1) h) x := by
  induction n generalizing b x with
  | zero => simp [full,quiet]
  | succ n ih =>
    rw [sum_range_succ, show n+1-n=1 by omega]
    have e (j : ℕ) (hj : j ∈ range n) :
        out (peak D (n+1-j) b) (out (quiet D j 1) h) x =
        ∑ a ∈ letters D, branch a (out (peak D (n-j) (max 1 (b/alpha a)))
          (out (quiet D j 1) h)) x := by
      rw [show n+1-j=n-j+1 by have := mem_range.mp hj; omega,peak,out_grow]
    rw [sum_congr rfl e,sum_comm,full,quiet,out_grow,out_grow,peak,out_grow,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    let c := max 1 (b/alpha a)
    have eq : out (full D n) h = fun y => out (quiet D n c) h y +
        ∑ j ∈ range n, out (peak D (n-j) c) (out (quiet D j 1) h) y := funext (ih c)
    rw [eq, branch_add,branch_sum]
    by_cases p : alpha a < b
    · have hc : c = b/alpha a := max_eq_right ((one_le_div (alpha_pos a)).mpr p.le)
      have hq : ¬ b/alpha a ≤ 1 := not_le.mpr ((one_lt_div (alpha_pos a)).mpr p)
      dsimp only [c] at hc
      simp only [c,hc,ite_eq_left p,peak,ite_eq_right hq]
      have hz (u : Field3) : branch a (out ∅ u) x = 0 := by
        rw [branch_single]
        rcases pull_range [a] x with z|⟨y,z⟩ <;> simp [z,out]
      rw [hz,add_zero]
    · have hc : c = 1 := max_eq_left ((div_le_one (alpha_pos a)).mpr (le_of_not_gt p))
      have hu (u : Field3) : out {[]} u = u := by ext; simp [out,amp,pull]
      have hz : branch a (out ∅ h) x = 0 := by
        rw [branch_single]
        rcases pull_range [a] x with z|⟨y,z⟩ <;> simp [z,out]
      dsimp only [c] at hc
      simp only [c,hc, ite_eq_right p, peak, ite_eq_left (by norm_num : (1:ℝ) ≤ 1),hz,hu,zero_add]
      ring

end
end Syracuse.Peak
