import Exact3
import Complete3

open MeasureTheory Filter Topology
open scoped ENNReal
namespace Syracuse

/-- Exact asymptotic and the strict certified numerical bound for the original series. -/
theorem exact_certified :
    (∀ a : ℕ → ℕ, HasSum (term3 a) (series3 a)) ∧
    Measurable density3 ∧ Integrable density3 H ∧ (∀ᵐ x ∂H, 0 ≤ density3 x) ∧
    gaps3.map series3 = H.withDensity (fun x => ENNReal.ofReal (density3 x)) ∧
    Integrable (fun x => front x * back x) H ∧
    54759/100000 < coefficient ∧
    Tendsto (fun t : ℝ => t^2 * H.real {x | t < density3 x}) atTop (𝓝 coefficient) ∧
    ∀ᶠ t : ℝ in atTop, 54759/100000 < t^2 * H.real {x | t < density3 x} := by
  obtain ⟨hs,hm,hi,hp,hl,hf,_,ht⟩ := exact_law
  obtain ⟨bound,ev⟩ := if_convergent ht
  exact ⟨hs,hm,hi,hp,hl,hf,bound,ht,ev⟩

#print axioms exact_certified
end Syracuse
