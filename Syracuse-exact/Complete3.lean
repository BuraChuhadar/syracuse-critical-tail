import Conclusion3
import Mixing3
import Certificate

open MeasureTheory Filter Topology
open scoped ENNReal
namespace Syracuse

/-- The complete analytic result before discharging the integer computation.
    This version is independent of the native proof of that computation. -/
theorem analytic_theorem (pass : passes 16 = true) : TailStatement :=
  from_variation finite_variation pass

/-- Theorem 1. There is no law, mixing, integrability, or boundedness
    hypothesis in this statement. The limsup takes values in [0,∞]. -/
theorem end_to_end :
    (∀ a : ℕ → ℕ, HasSum (term3 a) (series3 a)) ∧
    Measurable density3 ∧ Integrable density3 H ∧ (∀ᵐ x ∂H, 0 ≤ density3 x) ∧
    gaps3.map series3 = H.withDensity (fun x => ENNReal.ofReal (density3 x)) ∧
    ENNReal.ofReal (54759/100000) <
      limsup (fun t : ℝ => ENNReal.ofReal (t^2 * H.real {x | t < density3 x})) atTop :=
  analytic_theorem checked17

/-- The same strict inequality for every representative of the density. -/
theorem any_density {d : Tri → ℝ} (hi : Integrable d H) (hn : ∀ᵐ x ∂H, 0 ≤ d x)
    (law : gaps3.map series3 = H.withDensity (fun x => ENNReal.ofReal (d x))) :
    ENNReal.ofReal (54759/100000) < criticalTail d :=
  version_independent end_to_end hi hn law

/-- Corollary. Whenever the rescaled density tail converges, its limit
    satisfies the bound and the strict inequality holds eventually. -/
theorem if_convergent {κ : ℝ} (h : Tendsto
    (fun t : ℝ => t^2 * H.real {x | t < density3 x}) atTop (𝓝 κ)) :
    54759/100000 < κ ∧
    ∀ᶠ t : ℝ in atTop, 54759/100000 < t^2 * H.real {x | t < density3 x} := by
  have a := coefficient_of_limit end_to_end h
  exact ⟨a, h.eventually (lt_mem_nhds a)⟩

#print axioms analytic_theorem
#print axioms end_to_end
#print axioms any_density
#print axioms if_convergent
end Syracuse

