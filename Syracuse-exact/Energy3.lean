import PairLaw
import Averages3

open MeasureTheory Filter Topology TaoCollatz
open scoped ENNReal

namespace Syracuse

private lemma dens_sq_int (n : ℕ) : Integrable (fun x => dens3 n x ^ 2) H :=
  red_integrable n (fun i => ((3:ℝ)^n * ((syracZ n) i).toReal)^2)

/-- The density increment has mean zero on every level n cylinder. Multiply
by the old value on each such cylinder, then sum over all residues. -/
private lemma old_increment (n : ℕ) :
    Integrable (fun x => dens3 n x * (dens3 (n+1) x - dens3 n x)) H ∧
      (∫ x, dens3 n x * (dens3 (n+1) x - dens3 n x) ∂H) = 0 := by
  classical
  let D := fun x => dens3 (n+1) x - dens3 n x
  let A := fun j : ZMod (3^n) => {x | red n x = j}
  let g := fun j x => ((3:ℝ)^n * ((syracZ n) j).toReal) * (A j).indicator D x
  have hA (j) : MeasurableSet (A j) := red_meas n (measurableSet_singleton j)
  have iD : Integrable D H := (dens3_int (n+1)).sub' (dens3_int n)
  have ig (j) : Integrable (g j) H := (iD.indicator (hA j)).const_mul _
  have eg (j) : (∫ x, g j x ∂H) = 0 := by
    unfold g D
    rw [integral_const_mul, integral_indicator (hA j),
      integral_sub (dens3_int (n+1)).integrableOn (dens3_int n).integrableOn,
      dens3_cylinder (Nat.le_succ n) j, dens3_cylinder le_rfl j, sub_self, mul_zero]
  have eq : (fun x => dens3 n x * (dens3 (n+1) x - dens3 n x)) =
      fun x => ∑ j, g j x := by
    funext x
    simp [g, A, D, Set.indicator, dens3, mul_ite]
  rw [eq]
  refine ⟨integrable_finsetSum _ fun j _ => ig j, ?_⟩
  rw [integral_finsetSum _ fun j _ => ig j]
  simp only [eg, Finset.sum_const_zero]

/-- Orthogonality turns the growth of the second moment into a square increment. -/
theorem energy_increment (n : ℕ) :
    (∫ x, (dens3 (n+1) x - dens3 n x)^2 ∂H) =
      (∫ x, dens3 (n+1) x ^ 2 ∂H) - (∫ x, dens3 n x ^ 2 ∂H) := by
  obtain ⟨hi, he⟩ := old_increment n
  have eq : (fun x => (dens3 (n+1) x - dens3 n x)^2) =
      fun x => dens3 (n+1) x ^ 2 - dens3 n x ^ 2 -
        2 * (dens3 n x * (dens3 (n+1) x - dens3 n x)) := by
    funext x
    ring
  rw [eq, integral_sub ((dens_sq_int (n+1)).sub' (dens_sq_int n)) (hi.const_mul 2),
    integral_sub (dens_sq_int (n+1)) (dens_sq_int n), integral_const_mul, he, mul_zero, sub_zero]

private lemma dens_scale (n : ℕ) (x : Tri) : dens3 n x = 3/2 * rN n x := by
  simp only [rN, mass3, dens3, ZMod.natCast_zmod_val]
  ring

private lemma dens_split (n : ℕ) (x : Tri) :
    dens3 (n+1) x = 3/2 * fN n (2*x) + 1/2 * dens3 (n+1) (2*x) := by
  rw [dens_scale, splitN, dens_scale]
  ring

private lemma double_square (g : Tri → ℝ) (hi : Integrable g H) :
    Integrable (fun x => g (2*x)) H ∧ (∫ x, g (2*x) ∂H) = ∫ x, g x ∂H := by
  refine ⟨double_mp.integrable_comp_of_integrable hi, ?_⟩
  have im : AEStronglyMeasurable g (H.map (fun x : Tri => 2*x)) := by
    rw [double_mp.map_eq]
    exact hi.aestronglyMeasurable
  rw [← integral_map double_mp.measurable.aemeasurable im, double_mp.map_eq]

/-- The affine branch before its factor 3/2 has the old second moment
divided by three, the Haar mass of its supporting residue class. -/
private lemma affine_square (n : ℕ) :
    Integrable (fun x => fN n (2*x) ^ 2) H ∧
    (∫ x, fN n (2*x) ^ 2 ∂H) = 1/3 * ∫ x, dens3 n x ^ 2 ∂H := by
  let g := fun x => fN n x ^ 2
  let w := fun i : ZMod (3^(n+1)) =>
    (if i.val % 3 = 1 then (3:ℝ)^n * mass3 n (i.val / 3) else 0)^2
  have ig : Integrable g H := red_integrable (n+1) w
  have mg : Measurable g := (measurable_of_countable w).comp (red_meas _)
  obtain ⟨hi, he⟩ := double_square g ig
  refine ⟨hi, he.trans ?_⟩
  have hs : MeasurableSet {x | red 1 x = 1} := red_meas 1 (measurableSet_singleton _)
  have rest : (∫ x in {x | red 1 x = 1}, g x ∂H) = ∫ x, g x ∂H := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : red 1 x = 1
    · exact Set.indicator_of_mem h g
    · rw [Set.indicator_of_notMem (show x ∉ {x | red 1 x = 1} from h)]
      simp [g, fN_off n x h]
  have h := integral_map (show AEMeasurable (fun x : Tri => 3*x+1) H by fun_prop)
    mg.aestronglyMeasurable
  rw [shift_map, integral_smul_measure, smul_eq_mul, rest] at h
  norm_num only [ENNReal.toReal_ofNat] at h
  have e : (∫ x, g (3*x+1) ∂H) = ∫ x, dens3 n x ^ 2 ∂H := by
    simp only [g, shiftN, dens_scale]
  rw [← e, ← h]
  ring

/-- The two full Haar branches at the next level. -/
private noncomputable def pairProd (n : ℕ) (x : Tri) :=
  (3/2 * fN n (2*x)) * (1/2 * dens3 (n+1) (2*x))

private lemma pairProd_nonneg (n : ℕ) (x : Tri) : 0 ≤ pairProd n x := by
  unfold pairProd fN mass3 dens3
  split <;> positivity

/-- Expanding the square of the split gives the two branch energies
3 Eₙ / 4 and Eₙ₊₁ / 4. The remaining term is twice the product. -/
private lemma pairProd_energy (n : ℕ) :
    Integrable (pairProd n) H ∧
    (∫ x, pairProd n x ∂H) = 3/8 * ∫ x, (dens3 (n+1) x - dens3 n x)^2 ∂H := by
  obtain ⟨ia, ea⟩ := affine_square n
  obtain ⟨ib, eb⟩ := double_square (fun x => dens3 (n+1) x ^ 2) (dens_sq_int _)
  have eq : pairProd n = fun x => 1/2 *
      (dens3 (n+1) x ^ 2 - 9/4 * fN n (2*x) ^ 2 - 1/4 * dens3 (n+1) (2*x) ^ 2) := by
    funext x
    unfold pairProd
    rw [dens_split n x]
    ring
  have ij := (dens_sq_int (n+1)).sub' (ia.const_mul (9/4:ℝ))
  have ik := ib.const_mul (1/4:ℝ)
  rw [eq]
  refine ⟨(ij.sub' ik).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub ij ik,
    integral_sub (dens_sq_int (n+1)) (ia.const_mul (9/4:ℝ)),
    integral_const_mul, integral_const_mul, ea, eb, energy_increment]
  ring

private lemma pairProd_limit (t : Converges3) :
    ∀ᵐ x ∂H, Tendsto (fun n => pairProd n x) atTop (𝓝 (front x * back x)) := by
  have td : ∀ᵐ x ∂H, Tendsto (fun n => dens3 (n+1) x) atTop (𝓝 (density3 x)) := by
    filter_upwards [t] with x hx
    simp only [dens_scale, density3]
    exact (hx.comp (tendsto_add_atTop_nat 1)).const_mul _
  filter_upwards [td, double_mp.quasiMeasurePreserving.ae td, two_branches t] with x ha hb h
  have hback : Tendsto (fun n => 1/2 * dens3 (n+1) (2*x)) atTop (𝓝 (back x)) :=
    hb.const_mul _
  have hfront : Tendsto (fun n => 3/2 * fN n (2*x)) atTop (𝓝 (front x)) := by
    have hfb : front x = density3 x - back x := by
      unfold front back density3
      rw [h.2.2]
      ring
    rw [hfb]
    apply (ha.sub hback).congr'
    filter_upwards with n
    exact sub_eq_of_eq_add (dens_split n x)
  exact hfront.mul hback

/-- Bounded second moments of the increments suffice for a finite mixed moment.
The second moments of the densities themselves need not stay bounded. -/
theorem integrable_overlap (t : Converges3)
    (bound : ∃ C : ℝ, ∀ n : ℕ, (∫ x, (dens3 (n+1) x - dens3 n x)^2 ∂H) ≤ C) :
    Integrable (fun x => front x * back x) H := by
  obtain ⟨C, hC⟩ := bound
  have mf : Measurable front := measurable_const.mul (measB.comp double_mp.measurable)
  have mb : Measurable back := measurable_const.mul (measDensity.comp double_mp.measurable)
  have hn : 0 ≤ᵐ[H] fun x => front x * back x := by
    filter_upwards [pairProd_limit t] with x hx
    exact ge_of_tendsto hx (Eventually.of_forall fun n => pairProd_nonneg n x)
  refine ⟨(mf.mul mb).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  let F := fun n x => ENNReal.ofReal (pairProd n x)
  have hm (n : ℕ) : AEMeasurable (F n) H :=
    (pairProd_energy n).1.aemeasurable.ennreal_ofReal
  calc
    _ = ∫⁻ x, liminf (fun n => F n x) atTop ∂H := by
      apply lintegral_congr_ae
      filter_upwards [pairProd_limit t] with x hx
      exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, F n x ∂H) atTop := lintegral_liminf_le' hm
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (3/8 * C)) atTop := by
      refine liminf_le_liminf ?_
      filter_upwards with n
      have hg : 0 ≤ᵐ[H] pairProd n := ae_of_all _ (pairProd_nonneg n)
      unfold F
      rw [← ofReal_integral_eq_lintegral_ofReal (pairProd_energy n).1 hg,
        (pairProd_energy n).2]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hC n) (by norm_num))
    _ < ∞ := by rw [liminf_const]; exact ENNReal.ofReal_lt_top

#print axioms energy_increment
#print axioms integrable_overlap

end Syracuse
