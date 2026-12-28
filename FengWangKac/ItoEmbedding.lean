import FengWangKac.ItoLocalization
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # Predictable integrands taking values in an isometric noise block -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]
  {u v : ℝ × Ω → E} {S : Space Ω H} {J : E →ₗᵢ[ℝ] H} {n : ℕ}
open InnerProductSpace Submodule

structure Embedded (ℱ : Filtration ℝ mΩ) (S : Space Ω H)
    (J : E →ₗᵢ[ℝ] H) (u : ℝ × Ω → E) : Prop where
  measurable : Measurable[predictable ℱ] u
  attained : Attained S (J ∘ u)

omit [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace H]

omit [BorelSpace E] [SecondCountableTopology E] in
theorem Embedded.zero (ℱ : Filtration ℝ mΩ) (S : Space Ω H) (J : E →ₗᵢ[ℝ] H) :
    Embedded ℱ S J 0 := by
  constructor
  · exact measurable_const
  rw [show J ∘ (0 : ℝ × Ω → E) = 0 by ext; simp]
  exact Attained.zero S

theorem Embedded.add (hu : Embedded ℱ S J u) (hv : Embedded ℱ S J v) :
    Embedded ℱ S J (u + v) := by
  constructor
  · letI := predictable ℱ
    exact hu.measurable.add hv.measurable
  rw [show J ∘ (u+v) = J ∘ u + J ∘ v by ext; simp]
  exact hu.attained.add hv.attained

theorem Embedded.sub (hu : Embedded ℱ S J u) (hv : Embedded ℱ S J v) :
    Embedded ℱ S J (u - v) := by
  constructor
  · letI := predictable ℱ
    exact hu.measurable.sub hv.measurable
  rw [show J ∘ (u-v) = J ∘ u - J ∘ v by ext; simp]
  exact hu.attained.sub hv.attained

end FengWangKac.Ito
