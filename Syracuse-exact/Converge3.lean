import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace Syracuse

/-- Summable L¹ increments give a density, convergence almost everywhere
    along the whole sequence, and convergence of all cylinder masses. -/
theorem variation_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (d : ℕ → X → ℝ) (hd : ∀ n, Integrable (d n) μ)
    (h : Summable fun n => ∫ x, ‖d (n+1) x - d n x‖ ∂μ) :
    ∃ ρ : X → ℝ, Integrable ρ μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 (ρ x))) ∧
      ∀ s : Set X, Tendsto (fun n => ∫ x in s, d n x ∂μ) atTop (𝓝 (∫ x in s, ρ x ∂μ)) := by
  let δ := fun n x => d (n+1) x - d n x
  have hi (n : ℕ) : Integrable (δ n) μ := (hd (n+1)).sub' (hd n)
  let F := fun n => (hi n).toL1 (δ n)
  have hs : Summable fun n => ‖F n‖ := by
    refine h.congr fun n => ?_
    change (∫ x, ‖δ n x‖ ∂μ) = ‖(hi n).toL1 (δ n)‖
    rw [Integrable.norm_toL1_eq_lintegral_norm,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => norm_nonneg (δ n x))
        (hi n).norm.aestronglyMeasurable]
  let g := ∑' n, F n
  have hg : Integrable (fun x => g x) μ := L1.integrable_coeFn g
  have ha : ∀ᵐ x ∂μ, HasSum (fun n => δ n x) (g x) := by
    have eq : ∀ᵐ x ∂μ, ∀ n, F n x = δ n x :=
      ae_all_iff.mpr fun n => (hi n).coeFn_toL1
    filter_upwards [Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hs),eq]
      with x hx he
    rw [← funext he]
    exact hx
  refine ⟨fun x => d 0 x + g x, (hd 0).add hg, ?_, ?_⟩
  · filter_upwards [ha] with x hx
    have t := (tendsto_const_nhds (x := d 0 x)).add hx.tendsto_sum_nat
    apply t.congr'
    filter_upwards with n
    change d 0 x + (∑ i ∈ range n, (d (i+1) x - d i x)) = d n x
    rw [sum_range_sub (fun i => d i x)]
    ring
  intro s
  have hb : Summable fun n => ∫ x in s, ‖δ n x‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => setIntegral_le_integral (hi n).norm (ae_of_all _ fun _ => norm_nonneg _)) h
  have hc := hasSum_integral_of_summable_integral_norm
    (μ := μ.restrict s) (F := δ) (fun n => (hi n).restrict) hb
  have e : (fun x => ∑' n, δ n x) =ᵐ[μ] fun x => g x := by
    filter_upwards [ha] with x hx using hx.tsum_eq
  rw [integral_add (hd 0).restrict hg.restrict, ← integral_congr_ae (ae_restrict_of_ae e)]
  apply ((tendsto_const_nhds (x := ∫ x in s, d 0 x ∂μ)).add hc.tendsto_sum_nat).congr'
  filter_upwards with n
  have e' (i : ℕ) : (∫ x in s, δ i x ∂μ) =
      (∫ x in s, d (i+1) x ∂μ) - (∫ x in s, d i x ∂μ) :=
    integral_sub (hd _).restrict (hd _).restrict
  simp only [e', sum_range_sub (fun i => ∫ x in s, d i x ∂μ)]
  ring

#print axioms variation_limit
end Syracuse

