import FengWangKac.BoltzmannDissipationTest

/-! # The square field of a finite-frequency reversible jump -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

namespace Jump

variable {Ω : Type} [MeasurableSpace Ω] {π₁ : Measure Ω} {J₀ : Jump π₁}
  {P₀ G₀ φ₀ : Ω → ℝ}

def carre (J₀ : Jump π₁) (φ₀ : Ω → ℝ) (v : Ω) :=
  ∫ σ, J₀.rate (v,σ) * J₀.move φ₀ (v,σ) ^ 2 ∂surface

theorem Bounded.square_test (hh : J₀.Bounded K) (hi : Integrable P₀ π₁)
    (hm : AEStronglyMeasurable φ₀ π₁) (hb : ∀ v, ‖φ₀ v‖ ≤ B) :
    Integrable (J₀.driftTerm P₀ φ₀) J₀.law ∧ Integrable (J₀.squareTerm P₀ φ₀) J₀.law := by
  have he := hh.test_move hi hm hb
  have hn : AEStronglyMeasurable (J₀.move φ₀) J₀.law :=
    (J₀.target_meas hm).sub (J₀.source_meas hm)
  have hx : ∀ z, ‖J₀.move φ₀ z‖ ≤ B+B :=
    fun z => (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
  refine ⟨by simpa only [driftTerm,mul_comm] using he,?_⟩
  refine (he.bdd_mul hn ⟨_,hx⟩).congr (ae_of_all _ fun z => ?_)
  dsimp only [squareTerm]
  ring

theorem carre_integral [SFinite π₁] (hi : Integrable (J₀.squareTerm P₀ φ₀) J₀.law) :
    Integrable (fun x => P₀ x * J₀.carre φ₀ x) π₁ ∧
      (∫ z, J₀.squareTerm P₀ φ₀ z ∂J₀.law) = ∫ x, P₀ x * J₀.carre φ₀ x ∂π₁ := by
  have hh := (J₀.law_integrable.mp hi).integral_prod_left
  rw [disintegrate hi]
  simp only [carre,squareTerm,mul_left_comm (J₀.rate _) (P₀ _) _,integral_const_mul] at hh ⊢
  exact ⟨hh,trivial⟩

theorem Bounded.carre_bound [SFinite π₁] (hh : J₀.Bounded K) (hi : Integrable P₀ π₁)
    (hm : AEStronglyMeasurable φ₀ π₁) (hb : ∀ v, ‖φ₀ v‖ ≤ B)
    (h : J₀.FiniteTerms P₀ G₀) (hf : ∀ᵐ a ∂π₁, 0 ≤ P₀ a) (hg : ∀ a, 0 < G₀ a)
    (he : ∀ z, G₀ (J₀.target z) = G₀ z.1) (s : ℝ) :
    s * (∫ x, P₀ x * J₀.generator φ₀ x ∂π₁) ≤
      (∫ z, J₀.costFlux P₀ G₀ z ∂J₀.law) + s^2 * (∫ x, P₀ x * J₀.carre φ₀ x ∂π₁) := by
  obtain ⟨hu,hv⟩ := hh.square_test hi hm hb
  rw [← (carre_integral hv).2]
  exact h.test_dissipation hf hg he hu hv s

end Jump

end FengWangKac.Boltzmann
