import FengWangKac.BoltzmannRadialPressureStep

/-! # Exterior bicone pressure with linear angular decay and a uniform error -/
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
namespace RadialPressure
open AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O O₁ O₂ : Orthogonal} {ξ' ζ d' : Direction} {o z' : Velocity}

theorem Comparable.telescope (h : Comparable f o D) (hm : Mass f κ K) (hD : 0 < D)
    (hk : 0 < κ) (hθ : 0 < θ) (hu : θ ≤ 1/65536)
    (x : Velocity) (e : Direction) :
    ∀ r > (0:ℝ), part f x e κ θ r ≤ 2^κ + cost D κ*θ*triple f x κ r +
      K*2^κ*toll ‖x-o‖ r := by
  let E := fun r => part f x e κ θ r ≤ 2^κ + cost D κ*θ*triple f x κ r +
      K*2^κ*toll ‖x-o‖ r
  have h₀ (r : ℝ) (hr : 1/2 ≤ r) : E r := by
    have hK := hm.pos
    exact (RadialPressure.coarse hm.density hk hr x e θ).trans
      ((le_add_of_nonneg_right (mul_nonneg (mul_pos (cost_pos hD κ) hθ).le
        (triple_nonneg hm.density x κ r))).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (toll_nonneg _ _))))
  have h₁ : ∀ r ∈ Ioc (0:ℝ) 1, E r := by
    refine LogMorrey.descend 1 ?_
    intro r hr ih
    rcases le_total 1 (2*r) with h₂|h₂
    · exact h₀ _ (by linarith)
    have h₃ := ih _ (left_mem_Icc.mpr h₂)
    have h₄ := h.all_layers hm hD hk hr.1 hθ hu x e
    unfold E at *
    linarith only [h₃,h₄]
  intro r hr
  rcases le_total r 1 with h₂|h₂
  · exact h₁ _ ⟨hr,h₂⟩
  exact h₀ _ (by linarith)

theorem Comparable.pressure (h : Comparable f o D) (hm : Mass f κ K) (hD : 0 < D)
    (hk : 0 < κ) (hθ : 0 < θ) (hu : θ ≤ 1/65536)
    (x : Velocity) (e : Direction) (hr : 0 < r) :
    part f x e κ θ r ≤ 3 * cost D κ * θ * tail f x κ r +
      (2^κ + (cost D κ*θ+32)*(K*2^κ)) := by
  have h₁ := mul_le_mul_of_nonneg_left (triple_bound hm hk hr x)
    (mul_pos (cost_pos hD κ) hθ).le
  have hK := hm.pos
  have h₂ := mul_le_mul_of_nonneg_left (toll_le (norm_nonneg (x-o)) hr)
    (by positivity : 0 ≤ K*2^κ)
  linarith only [h₁,h₂,h.telescope hm hD hk hθ hu x e r hr]

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
