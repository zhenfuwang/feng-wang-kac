import FengWangKac.ItoFastLimit

/-! # Approximation of integrands on all finite windows -/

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

def Attained (S : Space Ω E) (u : ℝ × Ω → E) : Prop := ∃ M, (u,M) ∈ S

def Approx (Q : Measure Ω) (S : Space Ω E) (u : ℝ × Ω → E) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∃ p ∈ S, (∫ w, ‖p.1 w - u w‖ ^ 2 ∂window Q 0 T) ≤ ε

def Fast (Q : Measure Ω) (F : ℕ → ℝ × Ω → E) (u : ℝ × Ω → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → ∀ᶠ n in atTop,
    (∫ w, ‖F n w - u w‖ ^ 2 ∂window Q 0 T) ≤ C * speed n

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] [NormedSpace ℝ E] in
theorem square_triangle (x y z : E) :
    ‖x - z‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖z - y‖ ^ 2) := by
  have h := dist_triangle x y z
  rw [dist_comm y z,dist_eq_norm,dist_eq_norm,dist_eq_norm] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖x-y‖ - ‖z-y‖)]

end FengWangKac.Ito
