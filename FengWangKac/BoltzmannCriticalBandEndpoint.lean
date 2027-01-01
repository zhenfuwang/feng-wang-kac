import FengWangKac.BoltzmannCriticalBandDistribution

/-! # An exact weak critical endpoint test for positive-time regularity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

/-- The critical exponent is larger than three for a strictly supercritical pair. -/
def exponent (γ ν₀ : ℝ) := 3/(3+γ+ν₀)

theorem exponent_gt (hγ : VerySoft γ) (hν : 0 < ν₀) (hc : γ+ν₀ < -2) :
    3 < exponent γ ν₀ := by
  have h : 0 < 3+γ+ν₀ := by linarith [hγ.1]
  exact (lt_div_iff₀ h).mpr (by linarith)

theorem balance (hγ : VerySoft γ) (hν : 0 < ν₀) :
    (-γ-ν₀-3)*(1-exponent γ ν₀) = -γ-ν₀ := by
  have h : 0 < 3+γ+ν₀ := by linarith [hγ.1]
  unfold exponent
  field_simp
  ring

theorem Endpoint.test (h : Endpoint u T (exponent γ ν₀)) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2)
    (hj : 0 < j) (hδ : 0 < δ) (H : ℝ) :
    WindowMass.InteriorTest u T (-γ-ν₀) ν₀ j δ H := by
  obtain ⟨s,hs,X,hX⟩ := h.closed hl (by linarith [exponent_gt S.soft hb.exponent.1 hc])
  exact CriticalBand.test hl hb (by linarith) (by ring)
    (balance S.soft hb.exponent.1) hs.1 hs.2 hX hj hδ H

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    Endpoint u T (exponent γ ν₀) ↔ Partial.LocallyBounded u T := by
  have hn := hb.exponent.1
  obtain ⟨δ,hδ,h⟩ := WindowMass.criterion hl hb hc one_pos
  exact ⟨fun hh => (h T ht).mp (hh.test hl hb hc (by positivity) hδ 1),
    fun hh => endpoint_of_regular hl ht hh (by linarith [exponent_gt S.soft hn hc])⟩

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
