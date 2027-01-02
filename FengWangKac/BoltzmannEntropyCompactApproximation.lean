import FengWangKac.BoltzmannEntropyCompactDefect
import FengWangKac.BoltzmannEntropyCompactTest
import FengWangKac.BoltzmannEntropyCompactCutoff

/-! # One finite angular law approximates an entire entropy production sublevel -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem test_approx (hb : PowerAngles b β ν₀ (π/2) l D) (J K : ℝ) (hε : 0 < ε) :
    ∃ b' : Angular, b'.Cutoff ∧ b'.Folded ∧
      ∀ ⦃f : Velocity → ℝ⦄ ⦃γ c C a A L : ℝ⦄, LogSlice f c C a A L →
        VerySoft γ → moment 3 f ≤ J → dissipationRate b γ f ≤ K →
        ∀ P : UnitTest, |(∫ v, P.val v ∂gain b' f) - ∫ v, P.val v ∂velocityLaw f| ≤ ε := by
  obtain ⟨δ,hd,hd'⟩ := choose_length (36*J) (half_pos hε)
  obtain ⟨b',hc,hf,hb',hm⟩ := cut_mass hb (δ⁻¹*(4*K)/(ε/2))
  refine ⟨b',hc,hf,?_⟩
  intro f γ c C a A L h hγ hJ hK P
  apply le_of_mul_le_mul_left _ hc.mass_pos
  rw [← abs_of_pos hc.mass_pos,← abs_mul,abs_of_pos hc.mass_pos]
  refine ((test_defect hc h.density P).trans (weighted_defect hb.folded hc hb' hγ h hJ hd)).trans ?_
  have he := (div_le_iff₀ (half_pos hε)).mp hm
  linarith only [he,mul_le_mul_of_nonneg_left hd' hc.mass_pos.le,
    mul_le_mul_of_nonneg_left hK (inv_pos.mpr hd).le]

theorem bounded_approx (hb : PowerAngles b β ν₀ (π/2) l D) (J K : ℝ)
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ b' : Angular, b'.Cutoff ∧ b'.Folded ∧
      ∀ ⦃f : Velocity → ℝ⦄ ⦃γ c C a A L : ℝ⦄, LogSlice f c C a A L →
        VerySoft γ → moment 3 f ≤ J → dissipationRate b γ f ≤ K →
        ∀ ψ : Velocity → ℝ, Measurable ψ → (∀ v, ‖ψ v‖ ≤ M) →
          |(∫ v, ψ v ∂gain b' f) - ∫ v, ψ v ∂velocityLaw f| ≤ ε := by
  obtain ⟨b',hc,hd,h⟩ := test_approx hb J K (div_pos hε hM)
  refine ⟨b',hc,hd,?_⟩
  intro f γ c C a A L hf hγ hJ hK ψ hm hu
  have hh := h hf hγ hJ hK ⟨fun v => ψ v/M,hm.div_const _,fun v => by
    rw [norm_div,Real.norm_of_nonneg hM.le,div_le_one hM]
    exact hu _⟩
  simp only [integral_div,← sub_div,abs_div,abs_of_pos hM] at hh
  exact (div_le_div_iff_of_pos_right hM).mp hh

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
