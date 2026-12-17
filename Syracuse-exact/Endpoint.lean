import Transfer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open MeasureTheory Filter Topology

open scoped ENNReal
namespace Syracuse

private noncomputable def gap (p : ℝ) := 1 - (3/2 : ℝ)^p/3 - (1/2 : ℝ)^p
private noncomputable def rate : ℝ := 3/4 * (Real.log 3 - 4/3 * Real.log 2)

private lemma rate_pos : 0 < rate := by
  unfold rate
  linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]

private theorem gapLimit :
    Tendsto (fun p : ℝ => gap p / (2-p)) (𝓝[<] 2) (𝓝 rate) := by
  have power (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t : ℝ => x^t) (x^2 * Real.log x) 2 := by
    have h := ((hasDerivAt_id' (2:ℝ)).const_mul (Real.log x)).exp
    simp only [mul_one, ← Real.rpow_def_of_pos hx, Real.rpow_two] at h
    exact h
  have hd : HasDerivAt gap (-rate) 2 := by
    have h := ((hasDerivAt_const (2:ℝ) (1:ℝ)).sub
      ((power (3/2) (by norm_num)).div_const 3)).sub (power (1/2) (by norm_num))
    convert h using 1
    · rfl
    unfold rate
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  have hg : gap 2 = 0 := by norm_num [gap, Real.rpow_two]
  have h := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (show 𝓝[<] (2:ℝ) ≤ 𝓝[≠] 2 from nhdsWithin_mono _ fun _ hx => ne_of_lt hx)).neg
  rw [neg_neg] at h
  apply h.congr'
  filter_upwards with p
  rw [slope_def_field, hg, sub_zero, ← div_neg_eq_neg_div, neg_sub]

private noncomputable def mix (a b p : ℝ) := (a+b)^p - a^p - b^p

private lemma mix_nonneg (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    0 ≤ mix a b p := by
  have aux (x : ℝ) (hx : 0 ≤ x) : x^p = x^(p-1) * x := by
    rw [← Real.rpow_add_one' hx (by linarith), sub_add_cancel]
  unfold mix
  rw [aux _ (add_nonneg ha hb), aux a ha, aux b hb, mul_add]
  have h1 := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) (sub_nonneg.mpr hp.le)) ha
  have h2 := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hb (le_add_of_nonneg_left ha) (sub_nonneg.mpr hp.le)) hb
  linarith only [h1,h2]

private lemma mix_limit (a b : ℝ) :
    Tendsto (mix a b) (𝓝[<] 2) (𝓝 (2*(a*b))) := by
  have aux (x : ℝ) : Tendsto (fun p : ℝ => x^p) (𝓝[<] 2) (𝓝 (x^2)) := by
    have h := (tendsto_const_nhds (x := x)).rpow
      (show Tendsto id (𝓝[<] (2:ℝ)) (𝓝 2) from nhdsWithin_le_nhds)
      (Or.inr (by norm_num))
    rwa [Real.rpow_two] at h
  have eq : 2*(a*b) = (a+b)^2 - a^2 - b^2 := by ring
  rw [eq]
  exact ((aux (a+b)).sub (aux a)).sub (aux b)

private lemma nearTwo : ∀ᶠ p : ℝ in 𝓝[<] 2, 1 < p ∧ p < 2 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (1:ℝ) < 2))).and
    self_mem_nhdsWithin

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {r : Ω → ℝ}

/-- Inputs for the limsup proof. At each subcritical exponent the two
    rescaled branches are integrable and have the indicated moments. -/
structure MomentLaw (ν : Measure Ω) (r : Ω → ℝ) where
  f : Ω → ℝ
  b : Ω → ℝ
  w : Ω → ℝ
  mf : AEMeasurable f ν
  mb : AEMeasurable b ν
  hf : ∀ᵐ x ∂ν, 0 ≤ f x
  hb : ∀ᵐ x ∂ν, 0 ≤ b x
  hr : ∀ᵐ x ∂ν, r x = f x + b x
  hw : ∀ᵐ x ∂ν, 0 ≤ w x
  hs : ∀ᵐ x ∂ν, f x ≠ 0 → 1 ≤ w x
  iw : Integrable w ν
  ew : (∫ x, w x ∂ν) ≤ 1/3
  ir : ∀ p : ℝ, 1 < p → p < 2 → Integrable (fun x => r x ^ p) ν
  iF : ∀ p : ℝ, 1 < p → p < 2 → Integrable (fun x => f x ^ p) ν
  ib : ∀ p : ℝ, 1 < p → p < 2 → Integrable (fun x => b x ^ p) ν
  ef : ∀ p : ℝ, 1 < p → p < 2 → (∫ x, f x ^ p ∂ν) =
      (3/2 : ℝ)^p/3 * ∫ x, r x ^ p ∂ν
  eb : ∀ p : ℝ, 1 < p → p < 2 → (∫ x, b x ^ p ∂ν) =
      (1/2 : ℝ)^p * ∫ x, r x ^ p ∂ν

private theorem mix_integral (S : MomentLaw ν r) (p : ℝ) (hp : 1 < p) (hp' : p < 2) :
    (∫⁻ x, ENNReal.ofReal (mix (S.f x) (S.b x) p) ∂ν) =
      ENNReal.ofReal (gap p * (∫ x, r x ^ p ∂ν)) := by
  have eq : (fun x => mix (S.f x) (S.b x) p) =ᵐ[ν]
      fun x => r x ^ p - S.f x ^ p - S.b x ^ p := by
    filter_upwards [S.hr] with x hx
    simp only [hx, mix]
  have nn : 0 ≤ᵐ[ν] fun x => mix (S.f x) (S.b x) p := by
    filter_upwards [S.hf,S.hb] with x hx hy
    exact mix_nonneg _ _ _ hx hy hp
  have i := (S.ir p hp hp').sub' (S.iF p hp hp')
  have j := S.ib p hp hp'
  rw [← ofReal_integral_eq_lintegral_ofReal ((i.sub' j).congr eq.symm) nn,
    integral_congr_ae eq, integral_sub i j, integral_sub (S.ir p hp hp') (S.iF p hp hp'),
    S.ef p hp hp', S.eb p hp hp']
  unfold gap
  congr 1
  ring

private theorem overlap_ceiling (S : MomentLaw ν r) {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (upper : ∀ p : ℝ, 1 < p → p < 2 →
      (∫ x, r x ^ p ∂ν) ≤ T^p + p*c*T^(p-2)/(2-p)) :
    Integrable (fun x => S.f x * S.b x) ν ∧
    (∫ x, S.f x * S.b x ∂ν) ≤ rate * c := by
  let F := fun p x => ENNReal.ofReal (mix (S.f x) (S.b x) p)
  let B := fun p : ℝ => gap p / (2-p) * ((2-p)*T^p + p*c*T^(p-2))
  have ht : Tendsto (fun p : ℝ => p) (𝓝[<] 2) (𝓝 2) := nhdsWithin_le_nhds
  have hp : Tendsto B (𝓝[<] 2) (𝓝 (rate * (2*c))) := by
    have a := (tendsto_const_nhds (x := T)).rpow ht (Or.inl hT.ne')
    have b := (tendsto_const_nhds (x := T)).rpow
      (ht.sub (tendsto_const_nhds (x := (2:ℝ)))) (Or.inl hT.ne')
    have h := gapLimit.mul (((tendsto_const_nhds (x := (2:ℝ))).sub ht |>.mul a).add
      ((ht.mul (tendsto_const_nhds (x := c))).mul b))
    simp only [sub_self, Real.rpow_zero, zero_mul, zero_add, mul_one] at h
    exact h
  have lim : (∫⁻ x, ENNReal.ofReal (2 * (S.f x * S.b x)) ∂ν) ≤
      ENNReal.ofReal (rate * (2*c)) := by
    have meas (p : ℝ) : AEMeasurable (F p) ν :=
      ((((S.mf.add S.mb).pow_const p).sub (S.mf.pow_const p)).sub
        (S.mb.pow_const p)).ennreal_ofReal
    calc
      _ = ∫⁻ x, liminf (fun p => F p x) (𝓝[<] 2) ∂ν := by
        apply lintegral_congr
        intro x
        exact (ENNReal.tendsto_ofReal (mix_limit (S.f x) (S.b x))).liminf_eq.symm
      _ ≤ liminf (fun p => ∫⁻ x, F p x ∂ν) (𝓝[<] 2) := lintegral_liminf_le' meas
      _ ≤ liminf (fun p => ENNReal.ofReal (B p)) (𝓝[<] 2) := by
        refine liminf_le_liminf ?_
        filter_upwards [nearTwo,gapLimit.eventually (lt_mem_nhds rate_pos)] with p hp2 hpos
        have gp : 0 < gap p := (lt_div_iff₀ (sub_pos.mpr hp2.2)).mp hpos |>
          fun h => by simpa only [zero_mul] using h
        unfold F
        rw [mix_integral S p hp2.1 hp2.2]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_left (upper p hp2.1 hp2.2) gp.le).trans_eq ?_
        unfold B
        have : 2-p ≠ 0 := (sub_pos.mpr hp2.2).ne'
        field_simp
      _ = _ := (ENNReal.tendsto_ofReal hp).liminf_eq
  have nn : 0 ≤ᵐ[ν] fun x => 2 * (S.f x * S.b x) := by
    filter_upwards [S.hf,S.hb] with x hx hy
    exact mul_nonneg (by norm_num) (mul_nonneg hx hy)
  have hi : Integrable (fun x => 2 * (S.f x * S.b x)) ν :=
    ⟨(aemeasurable_const.mul (S.mf.mul S.mb)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal nn).mpr (lt_of_le_of_lt lim ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi nn, integral_const_mul] at lim
  have h := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg rate_pos.le (mul_nonneg (by norm_num) hc))).mp lim
  constructor
  · have i := hi.const_mul (1/2:ℝ)
    apply i.congr
    filter_upwards with x
    change 1/2 * (2 * (S.f x * S.b x)) = _
    ring
  · linarith only [h]

/-- A uniform family of elementary moment estimates suffices for the
    coefficient bound. The cutoffs may depend on the error tolerance. -/
theorem moment_ceiling (A : Means) (C : Cells ν r A 16) (S : MomentLaw ν r)
    (c : ℝ) (hc : 0 ≤ c)
    (upper : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ p : ℝ, 1 < p → p < 2 →
      (∫ x, r x ^ p ∂ν) ≤ T^p + p*(c+ε)*T^(p-2)/(2-p))
    (finiteCheck : passes 16 = true) :
    36506/100000 < c := by
  have aux (ε : ℝ) (he : 0 < ε) : Integrable (fun x => S.f x * S.b x) ν ∧
      (∫ x, S.f x * S.b x ∂ν) ≤ rate * (c+ε) := by
    obtain ⟨T,hT,hu⟩ := upper ε he
    exact overlap_ceiling S hT (add_nonneg hc he.le) hu
  have hi := (aux 1 (by norm_num)).1
  have hI : (∫ x, S.f x * S.b x ∂ν) ≤ rate * c := by
    apply le_of_forall_pos_le_add
    intro ε he
    have h := (aux (ε / rate) (div_pos he rate_pos)).2
    rwa [mul_add, mul_div_cancel₀ _ rate_pos.ne'] at h
  have hr : ∀ᵐ x ∂ν, 0 ≤ r x := by
    filter_upwards [S.hf, S.hb, S.hr] with x hf hb hx
    rw [hx]
    exact add_nonneg hf hb
  have a : (1:ℝ) < 8/5 := by norm_num
  have b : (8/5:ℝ) < 2 := by norm_num
  have hm := moment_lower A 16 C finiteCheck hr (S.ir _ a b)
  exact integral_bound ν r S.f S.b S.w c S.hf S.hb S.hr S.hw S.hs
    (S.ir _ a b) (S.iF _ a b) (S.ib _ a b) hi S.iw (S.ef _ a b) (S.eb _ a b) S.ew hm hc hI

#print axioms moment_ceiling

end Syracuse

