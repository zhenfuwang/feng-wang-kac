import FengWangKac.BoltzmannHSEcfCylinder
import FengWangKac.BoltzmannCollisionCongr

/-! # Canonical representatives of the density and collision operator -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
theorem congr_value (h : f =ᵐ[volume] g) : value f = value g := by
  funext x
  unfold value mean sample
  congr 1
  funext r
  congr 1
  exact integral_congr_ae (h.mono fun _ hh => by simp only [hh])

theorem representative (hl : S.Limit φ u) (ht : 0 ≤ t) :
    let F := value (u t)
    let Q₀ := Boltzmann.Q (full b γ) F F
    F =ᵐ[volume] u t ∧ value (flux b γ (u t)) = value Q₀ ∧
      value (flux b γ (u t)) =ᵐ[volume] Q₀ := by
  intro F Q₀
  have he := value_ae (hl.density t ht)
  have hh : flux b γ (u t) =ᵐ[volume] Q₀ := by
    rw [Viscosity.flux_eq]
    exact Q_congr _ he.symm
  exact ⟨he,congr_value hh,(Signal.value_ae (flux_signal hl ht)).trans hh⟩

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
