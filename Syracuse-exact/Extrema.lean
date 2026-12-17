import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology Real

namespace Syracuse

/-!
We work with the forward semigroup of dilations. After taking logarithms
its generators are log 2 and -log (3/2). Dirichlet approximation produces
arbitrarily small nonzero steps with nonnegative exponents.
-/

private lemma small_log_step {ε : ℝ} (hε : 0 < ε) :
    ∃ m k : ℕ, (k : ℝ) * log 2 - m * log (3 / 2) ≠ 0 ∧
      |(k : ℝ) * log 2 - m * log (3 / 2)| < ε := by
  have ha : 0 < log 2 := log_pos (by norm_num)
  have hb : 0 < log (3 / 2) := log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (log 2 / ε)
  have hNp : 0 < N := Nat.cast_pos.mp ((div_pos ha hε).trans hN)
  have hδ : 1 / ((N : ℝ) + 1) < ε / log 2 := by
    rw [div_lt_div_iff₀ (by positivity) ha]
    linarith [(div_lt_iff₀ hε).mp hN]
  obtain ⟨m, hm, -, h⟩ := exists_nat_abs_mul_sub_round_le (log (3 / 2) / log 2) hNp
  let j := round (m * (log (3 / 2) / log 2))
  have hj : 0 ≤ j := by
    unfold j
    rw [round_eq, Int.floor_nonneg]
    positivity
  let k := j.toNat
  refine ⟨m, k, ?_, ?_⟩
  · intro he
    have hp := congrArg exp (sub_eq_zero.mp he)
    rw [exp_nat_mul, exp_nat_mul, exp_log (by norm_num), exp_log (by norm_num),
        div_pow, eq_div_iff (by positivity), ← pow_add] at hp
    have hp' : (2 : ℕ) ^ (k + m) = 3 ^ m := by exact_mod_cast hp
    have hd : 2 ∣ (3 : ℕ) ^ m := by
      rw [← hp']
      exact dvd_pow_self 2 (by omega)
    have := Nat.prime_two.dvd_of_dvd_pow hd
    norm_num at this
  · have hk : (k : ℝ) = j := by
      rw [← Int.cast_natCast, show (k : ℤ) = j from Int.toNat_of_nonneg hj]
    rw [hk, abs_sub_comm,
      show (m : ℝ) * log (3 / 2) - j * log 2 =
        (m * (log (3 / 2) / log 2) - j) * log 2 by
          rw [sub_mul, mul_assoc, div_mul_cancel₀ _ ha.ne'],
      abs_mul, abs_of_pos ha]
    exact (lt_div_iff₀ ha).mp (h.trans_lt hδ)

private lemma hit_interval {a b d y : ℝ} (hd : 0 < d) (hw : d < b - a) (hy : y ≤ a) :
    ∃ n : ℕ, a < y + n * d ∧ y + n * d < b := by
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy) hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((a - y) / d))
  refine ⟨⌊(a - y) / d⌋₊ + 1, ?_⟩
  push_cast
  constructor <;> linarith

private lemma log_scale_dense {a b : ℝ} (hab : a < b) :
    ∃ m k : ℕ, a < k * log 2 - m * log (3 / 2) ∧ k * log 2 - m * log (3 / 2) < b := by
  obtain ⟨m, k, hne, h⟩ := small_log_step (sub_pos.mpr hab)
  rcases lt_or_gt_of_ne hne with hd | hd
  · have hp : 0 < log 2 := log_pos (by norm_num)
    obtain ⟨l, hl⟩ := exists_nat_gt (b / log 2)
    obtain ⟨n, hu, hv⟩ := hit_interval (a := -b) (b := -a) (neg_pos.mpr hd)
      (by rw [abs_of_neg hd] at h; linarith) (neg_le_neg ((div_lt_iff₀ hp).mp hl).le)
    refine ⟨n * m, l + n * k, ?_⟩
    push_cast
    constructor <;> linarith
  · have hp : 0 < log (3 / 2) := log_pos (by norm_num)
    obtain ⟨l, hl⟩ := exists_nat_gt (-a / log (3 / 2))
    obtain ⟨n, hu, hv⟩ := hit_interval (a := a) (b := b) (y := -(l * log (3 / 2))) hd
      (by rwa [abs_of_pos hd] at h) (by linarith [(div_lt_iff₀ hp).mp hl])
    refine ⟨l + n * m, n * k, ?_⟩
    push_cast
    constructor <;> linarith

private lemma scale_dense {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ m k : ℕ, a < (2 : ℝ)^k * (2/3)^m ∧ (2 : ℝ)^k * (2/3)^m < b := by
  obtain ⟨m, k, h₁, h₂⟩ := log_scale_dense (log_lt_log ha hab)
  have h₃ := And.intro ((log_lt_iff_lt_exp ha).mp h₁) ((lt_log_iff_exp_lt (ha.trans hab)).mp h₂)
  rw [exp_sub, exp_nat_mul, exp_nat_mul, exp_log (by norm_num), exp_log (by norm_num),
      div_eq_mul_inv, ← inv_pow, inv_div] at h₃
  exact ⟨m, k, h₃⟩

/-- At an asymptotic maximum the two branches both approach the maximum. -/
private lemma harmonic_step (u : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ)
    (tx : Tendsto x atTop atTop)
    (tu : Tendsto (fun n => u (x n)) atTop (𝓝 L))
    (ub : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, u t ≤ L + ε)
    (harm : Tendsto (fun t => 4*u t - 3*u (2/3*t) - u (2*t)) atTop (𝓝 0)) :
    Tendsto (fun n => u (2/3*x n)) atTop (𝓝 L) ∧
      Tendsto (fun n => u (2*x n)) atTop (𝓝 L) := by
  have hh : Tendsto (fun n => 4*u (x n) - 3*u (2/3*x n) - u (2*x n)) atTop (𝓝 0) :=
    harm.comp tx
  have bounds (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop,
        (L - ε < u (2/3*x n) ∧ u (2/3*x n) < L + ε) ∧
        (L - ε < u (2*x n) ∧ u (2*x n) < L + ε) := by
    have hδ : 0 < ε / 10 := by positivity
    filter_upwards [tu.eventually_const_lt (show L - ε/10 < L by linarith),
      hh.eventually_lt_const hδ,
      (tx.const_mul_atTop (show (0:ℝ) < 2/3 by norm_num)).eventually (ub _ hδ),
      (tx.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).eventually (ub _ hδ)]
      with n h₁ h₂ h₃ h₄
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  constructor
  · refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [bounds _ (sub_pos.mpr ha)] with n hn using by simpa using hn.1.1
    · filter_upwards [bounds _ (sub_pos.mpr hb)] with n hn using by simpa using hn.1.2
  · refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [bounds _ (sub_pos.mpr ha)] with n hn using by simpa using hn.2.1
    · filter_upwards [bounds _ (sub_pos.mpr hb)] with n hn using by simpa using hn.2.2

private lemma propagate_scales (u : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ)
    (tx : Tendsto x atTop atTop)
    (tu : Tendsto (fun n => u (x n)) atTop (𝓝 L))
    (ub : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, u t ≤ L + ε)
    (harm : Tendsto (fun t => 4*u t - 3*u (2/3*t) - u (2*t)) atTop (𝓝 0)) (m k : ℕ) :
    Tendsto (fun n => u ((2 : ℝ)^k * (2/3)^m * x n)) atTop (𝓝 L) := by
  have half (i : ℕ) : Tendsto (fun n => u ((2/3)^i * x n)) atTop (𝓝 L) := by
    induction i with
    | zero => simpa using tu
    | succ i ih =>
      simpa only [pow_succ', mul_assoc] using
        (harmonic_step u L _ (tx.const_mul_atTop (show (0:ℝ) < (2/3)^i by positivity))
          ih ub harm).1
  induction k with
  | zero => simpa using half m
  | succ k ih =>
    simpa only [pow_succ', mul_assoc] using
      (harmonic_step u L _ (tx.const_mul_atTop (show (0:ℝ) < 2^k * (2/3)^m by positivity))
        ih ub harm).2

/-- The comparison controls interpolated values using scales on either side.
There is no sign condition on L. -/
private lemma sandwich_scales (u : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ)
    (tx : Tendsto x atTop atTop)
    (mono : ∀ s t : ℝ, 0 < s → s ≤ t → u t * s ≤ u s * t)
    (hs : ∀ m k : ℕ, Tendsto (fun n => u ((2 : ℝ)^k * (2/3)^m * x n)) atTop (𝓝 L))
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n => u (c * x n)) atTop (𝓝 L) := by
  have cmp (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      ∀ᶠ n in atTop, u (b * x n) * a ≤ u (a * x n) * b := by
    filter_upwards [tx.eventually (eventually_gt_atTop 0)] with n hn
    apply (mul_le_mul_iff_left₀ hn).mp
    rw [mul_assoc, mul_assoc]
    exact mono _ _ (mul_pos ha hn) (mul_le_mul_of_nonneg_right hab hn.le)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have ht : Tendsto (fun d : ℝ => a * d) (𝓝 c) (𝓝 (a*c)) :=
      tendsto_const_nhds.mul tendsto_id
    have h : {d : ℝ | a * d < L * c} ∈ 𝓝 c :=
      ht.eventually_lt_const (mul_lt_mul_of_pos_right ha hc)
    obtain ⟨b, hb, hw⟩ := exists_Ico_subset_of_mem_nhds h (exists_gt c)
    obtain ⟨m, k, h₁, h₂⟩ := scale_dense hc hb
    let d := (2 : ℝ)^k * (2/3)^m
    have hw' : a * d < L * c := hw (show d ∈ Set.Ico c b from ⟨h₁.le, h₂⟩)
    filter_upwards [((hs m k).mul_const c).eventually_const_lt hw', cmp c d hc h₁.le]
      with n hn hcmp
    exact (mul_lt_mul_iff_left₀ (hc.trans h₁)).mp (hn.trans_le hcmp)
  · have ht : Tendsto (fun d : ℝ => b * d) (𝓝 c) (𝓝 (b*c)) :=
      tendsto_const_nhds.mul tendsto_id
    have h : {d : ℝ | L * c < b * d} ∈ 𝓝 c :=
      ht.eventually_const_lt (mul_lt_mul_of_pos_right hb hc)
    obtain ⟨a, ⟨ha, ha'⟩, hw⟩ := exists_Ioc_subset_of_mem_nhds' h (half_lt_self hc)
    have ha₀ := (half_pos hc).trans_le ha
    obtain ⟨m, k, h₁, h₂⟩ := scale_dense ha₀ ha'
    let d := (2 : ℝ)^k * (2/3)^m
    have hd := ha₀.trans h₁
    have hw' : L * c < b * d := hw (show d ∈ Set.Ioc a c from ⟨h₁, h₂.le⟩)
    filter_upwards [((hs m k).mul_const c).eventually_lt_const hw', cmp d c hd h₂.le]
      with n hn hcmp
    exact (mul_lt_mul_iff_left₀ hd).mp (hcmp.trans_lt hn)

/-- A sequence approaching the upper extremum stays extremal after any fixed
positive dilation. -/
theorem extremal_scale (u : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ)
    (tx : Tendsto x atTop atTop)
    (tu : Tendsto (fun n => u (x n)) atTop (𝓝 L))
    (ub : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, u t ≤ L + ε)
    (mono : ∀ s t : ℝ, 0 < s → s ≤ t → u t * s ≤ u s * t)
    (harm : Tendsto (fun t => 4*u t - 3*u (2/3*t) - u (2*t)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n => u (c * x n)) atTop (𝓝 L) :=
  sandwich_scales u L x tx mono (propagate_scales u L x tx tu ub harm) c hc

/-- The lower extremum has the same dilation property. -/
theorem extremal_scale_low (u : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ)
    (tx : Tendsto x atTop atTop)
    (tu : Tendsto (fun n => u (x n)) atTop (𝓝 L))
    (ub : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, L - ε ≤ u t)
    (mono : ∀ s t : ℝ, 0 < s → s ≤ t → u t * s ≤ u s * t)
    (harm : Tendsto (fun t => 4*u t - 3*u (2/3*t) - u (2*t)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n => u (c * x n)) atTop (𝓝 L) := by
  have un : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, -u t ≤ -L + ε := by
    intro ε hε
    filter_upwards [ub _ hε] with t ht using by linarith
  have hn : Tendsto (fun t => 4*(-u t) - 3*(-u (2/3*t)) - (-u (2*t))) atTop (𝓝 0) := by
    have h := harm.neg
    rw [neg_zero] at h
    apply h.congr'
    filter_upwards with t
    ring
  refine sandwich_scales u L x tx mono (fun m k => ?_) c hc
  simpa only [neg_neg] using (propagate_scales (fun t => -u t) (-L) x tx tu.neg un hn m k).neg

#print axioms extremal_scale
#print axioms extremal_scale_low

end Syracuse

