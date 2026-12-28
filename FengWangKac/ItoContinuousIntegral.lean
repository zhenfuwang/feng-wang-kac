import FengWangKac.ItoFourthModulus
import FengWangKac.ItoGridDriver
import FengWangKac.ItoIntegrates
import FengWangKac.ItoReplace

/-! # Continuous adapted versions of stochastic integrals with fourth moment control -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

variable [IsFiniteMeasure Q] {f : ℝ × Ω → ℝ}
open KacProcess.Grid

theorem MaxFamily.continuous_integral (h : MaxFamily Q ℱ S) (hp : (u,M) ∈ S)
    (hu : UnitField Q u) (hf : Measurable[predictable ℱ] f) (hi : FiniteEnergy Q f)
    (hfour : FourthEnergy Q f) :
    ∃ L, (fun w => f w • u w,L) ∈ S ∧ Integrates Q ℱ M f L ∧
      ∀ᵐ x ∂Q, ContinuousOn (fun t => L t x) (Ici 0) := by
  obtain ⟨L,hL,_⟩ := h.exists_integral hp hu hf hi
  have hm := h.fourth_modulus hL (hfour.product hu)
  have hg : (fun w => f w • u w,gridVersion L) ∈ S := by
    refine h.modify hL (h.sound hL).field (h.sound hL).process.grid ?_
      (fun _ _ => EventuallyEq.rfl)
    intro t ht
    filter_upwards [fixed hm ht] with x hx
    exact hx.limUnder_eq.symm
  refine ⟨gridVersion L,hg,h.integrates hp hu hf hi hg,?_⟩
  filter_upwards [regular hm] with x hx
  exact hx.continuous

end FengWangKac.Ito
