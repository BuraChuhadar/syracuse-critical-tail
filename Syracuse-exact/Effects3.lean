import Pair3
open MeasureTheory Filter Topology
namespace Syracuse.RenewalPair

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X F B : Ω → ℝ} (P : RenewalPair μ X F B)
include P

lemma gain_limit (hi : Integrable (fun x => F x * B x) μ) :
    Tendsto (fun t : ℝ => ∫ x, gain t (F x) (B x) ∂μ) atTop
      (𝓝 (2 * ∫ x, F x * B x ∂μ)) := by
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * (F x * B x))
  · filter_upwards [eventually_ge_atTop 0] with t ht using (P.igain ht).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with t ht
    filter_upwards [P.ae_eq] with x h
    obtain ⟨hn,hb,_⟩ := gain_bounds ht h.1 h.2.1
    rwa [Real.norm_of_nonneg hn]
  · exact hi.const_mul _
  filter_upwards [P.ae_eq] with x h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (F x+B x)] with t ht using (gain_done h.1 h.2.1 ht).1.symm

lemma gain_le (hi : Integrable (fun x => F x * B x) μ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, gain t (F x) (B x) ∂μ) ≤ 2 * ∫ x, F x * B x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (P.igain ht) (hi.const_mul _)
  filter_upwards [P.ae_eq] with x h using (gain_bounds ht h.1 h.2.1).2.1

variable [IsFiniteMeasure μ]
lemma harmonic (hi : Integrable (fun x => F x * B x) μ) :
    Tendsto (fun t : ℝ => 4 * stop μ X t - 3 * stop μ X (2/3*t) - stop μ X (2*t))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => ∫ x, liftGain t (F x) (B x) ∂μ) atTop
      (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * (F x * B x))
    · filter_upwards with t
      have mf := P.af
      have mb := P.ab
      exact (show Measurable (fun x => liftGain t (F x) (B x)) by unfold liftGain; fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 0] with t ht
      filter_upwards [P.ae_eq] with x h
      obtain ⟨_,_,hn,hb⟩ := gain_bounds ht h.1 h.2.1
      rwa [Real.norm_of_nonneg hn]
    · exact hi.const_mul _
    filter_upwards [P.ae_eq] with x h
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (F x+B x)] with t ht using (gain_done h.1 h.2.1 ht).2.symm
  rw [integral_zero] at h0
  have h4 := h0.const_mul (4:ℝ)
  rw [mul_zero] at h4
  apply h4.congr'
  filter_upwards [eventually_ge_atTop 0] with t ht using P.lift_eq ht

lemma scale_mono (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    stop μ X t * s ≤ stop μ X s * t := by
  have h : (∫ x, max (X x - t) 0 ∂μ) ≤ ∫ x, max (X x - s) 0 ∂μ :=
    integral_mono (P.ix.sub' (integrable_const t)).pos_part
      (P.ix.sub' (integrable_const s)).pos_part
      (fun x => max_le_max (sub_le_sub_left hst (X x)) le_rfl)
  unfold stop
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hs.le (hs.le.trans hst))]

lemma stop_bound (hi : Integrable (fun x => F x * B x) μ) (t : ℝ) (ht : 0 < t) :
    |stop μ X t| ≤ 48 * ∫ x, F x * B x ∂μ := by
  let e := fun s : ℝ => ∫ x, max (X x - s) 0 ∂μ
  let D := 48 * ∫ x, F x * B x ∂μ
  have te : Tendsto e atTop (𝓝 0) := by
    have q : Tendsto e atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence X
      · filter_upwards with s using (P.ix.sub' (integrable_const s)).pos_part.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop 0] with s hs
        filter_upwards [P.nn] with x hx
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ hs) hx
      · exact P.ix
      filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (X x)] with s hs using (max_eq_right (sub_nonpos.mpr hs)).symm
    rwa [integral_zero] at q
  have step (s : ℝ) (hs : 0 < s) : e s - D / s ≤ e (2*s) - D / (2*s) := by
    have hx := P.window_eq hs.le
    have l := P.gain_le hi hs.le
    have h : s * (e s - e (2*s)) ≤ 12 * (∫ x, window s (X x) ∂μ) := by
      unfold e
      have i := (P.ix.sub' (integrable_const s)).pos_part
      have j := (P.ix.sub' (integrable_const (2*s))).pos_part
      rw [← integral_sub i j, ← integral_const_mul, ← integral_const_mul]
      apply integral_mono_ae ((i.sub' j).const_mul _) ((P.iwindow hs.le).const_mul _)
      exact ae_of_all _ fun x => (window_bounds (y := X x) hs.le).1
    rw [hx] at h
    field_simp
    unfold D
    rw [mul_comm s (2:ℝ)]
    linarith
  let y := fun n : ℕ => (2:ℝ)^n * t
  have ty : Tendsto y atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const ht
  have hy (n : ℕ) : e t - D/t ≤ e (y n) - D/(y n) := by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      rw [show y (n+1) = 2 * y n by unfold y; rw [pow_succ']; ring]
      exact ih.trans (step (y n) (by unfold y; positivity))
  have tt := (te.comp ty).sub (tendsto_const_nhds (x := D) |>.div_atTop ty)
  rw [sub_zero] at tt
  have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds tt hy
  have he : 0 ≤ e t := integral_nonneg (fun _ => le_max_right _ _)
  change |t * e t| ≤ D
  rw [abs_of_nonneg (mul_nonneg ht.le he), mul_comm]
  exact (le_div_iff₀ ht).mp (sub_nonpos.mp hh)

end Syracuse.RenewalPair
