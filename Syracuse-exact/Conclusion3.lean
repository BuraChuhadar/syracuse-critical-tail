import Actual3
import Finish3

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Syracuse

/-- The complete assertion, without data fields or model-specific assumptions.
    Keeping the concrete names visible makes it easy to check the normalizations. -/
def TailStatement : Prop :=
  (∀ a : ℕ → ℕ, HasSum (term3 a) (series3 a)) ∧
  Measurable density3 ∧ Integrable density3 H ∧ (∀ᵐ x ∂H, 0 ≤ density3 x) ∧
  gaps3.map series3 = H.withDensity (fun x => ENNReal.ofReal (density3 x)) ∧
  ENNReal.ofReal (54759/100000) <
    limsup (fun t : ℝ => ENNReal.ofReal (t^2 * H.real {x | t < density3 x})) atTop

theorem from_variation (summ : Summable diff3) (pass : passes 16 = true) : TailStatement := by
  have hd := (identify_density summ).2
  exact ⟨fun a => (summable3 a).hasSum, measDensity, hd.1, hd.2.1,
    cylinder_eq_law _ hd, critical_reduction summ pass⟩

/-- A change of Haar density representative cannot affect the inequality. -/
theorem version_independent (s : TailStatement) {d : Tri → ℝ} (hi : Integrable d H)
    (hn : ∀ᵐ x ∂H, 0 ≤ d x)
    (law : gaps3.map series3 = H.withDensity (fun x => ENNReal.ofReal (d x))) :
    ENNReal.ofReal (54759/100000) < criticalTail d := by
  obtain ⟨_,_,hd,hp,hg,hk⟩ := s
  have a := density_of_law hi hn law
  have b := density_of_law hd hp hg
  have e := unique_density hi hd (fun n i => (a.2.2 n i).trans (b.2.2 n i).symm)
  rw [same_tail e]
  exact hk

/-- Only the existence of a limit is needed to identify its lower bound. -/
theorem coefficient_of_limit (s : TailStatement) {κ : ℝ}
    (h : Tendsto (fun t : ℝ => t^2 * H.real {x | t < density3 x}) atTop (𝓝 κ)) :
    54759/100000 < κ := by
  have hk := s.2.2.2.2.2
  rw [(ENNReal.tendsto_ofReal h).limsup_eq] at hk
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp hk).1

#print axioms from_variation
#print axioms version_independent
#print axioms coefficient_of_limit

end Syracuse

