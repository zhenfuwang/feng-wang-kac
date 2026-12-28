import FengWangKac.ItoField

/-! # Linear families of integrands and their stochastic integrals -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}

abbrev Pair (Ω E : Type*) := (ℝ × Ω → E) × (ℝ → Ω → ℝ)

abbrev Space (Ω E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Submodule ℝ (Pair Ω E)

/-- A pair consists of a locally square integrable field and a real
process satisfying the conditional phase identity for that field. -/
structure Sound (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (p : Pair Ω E) : Prop where
  field : FiniteEnergy Q p.1
  process : Process ℱ p.2
  balance : Balance Q ℱ (wave p.2) (damping p.2 (energy p.1))

def Family (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (S : Space Ω E) : Prop :=
  ∀ ⦃p⦄, p ∈ S → Sound Q ℱ p

/-- The entire linear span is required to satisfy the phase identity.
This controls every mixed quadratic term. -/
def MaxFamily (Q : Measure Ω) (ℱ : Filtration ℝ mΩ) (S : Space Ω E) : Prop :=
  Maximal (Family Q ℱ) S

end FengWangKac.Ito
