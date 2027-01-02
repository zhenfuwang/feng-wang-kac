import FengWangKac.BoltzmannLandingAnnulus
import FengWangKac.BoltzmannLandingReserve

/-! # Summing annuli until the pressure first drops below threshold -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

open RadialPressure

theorem part_pressure (hf : Density f) (hr : 0 < r) (hk : 0 < κ)
    (x : Velocity) (e : Direction) (θ : ℝ) : part f x e κ θ r ≤ pressure f r κ x := by
  rw [pressure_eq hf hk hr]
  exact (setIntegral_le_integral (AngularPressure.outer_integrable hf hk hr x) (ae_of_all _
    (outer_nonneg hf x κ r))).trans
    (le_add_of_nonneg_left (mul_nonneg (mass_nn hf _ _) (by positivity)))

theorem Profile.sum (h : Profile u s T κ Z V H)
    (ht : t ∈ Icc s T) (hf : Density (u t)) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (hz : 1 ≤ Z) (hv : 0 ≤ V) (hθ : θ = 1/(16*Z)) (hH : 1 ≤ H)
    (hd : 0 ≤ d) (hc : 17*81*Z*V ≤ d/64) (x : Velocity) (e : Direction) :
    ∀ r > (0:ℝ), part (u t) x e κ θ r ≤ d/2*reserve (u t) x κ r + (3^κ*H+2^κ) := by
  have hk' : 0 < κ := by linarith
  let E := fun r => part (u t) x e κ θ r ≤ d/2*reserve (u t) x κ r + (3^κ*H+2^κ)
  have hn (r : ℝ) (hr : 0 < r) := mul_nonneg (show 0 ≤ d/2 by positivity)
    (reserve_nn hf hr hk' hu x)
  have h₀ (r : ℝ) (hr : 1/2 ≤ r) : E r := by
    exact (RadialPressure.coarse hf hk' hr x e θ).trans ((le_add_of_nonneg_left
      (show 0 ≤ 3^κ*H by positivity)).trans (le_add_of_nonneg_left (hn r (by linarith))))
  have h₁ : ∀ r ∈ Ioc (0:ℝ) 1, E r := by
    refine LogMorrey.descend 1 ?_
    intro r hr ih
    rcases le_total 1 (2*r) with h₂|h₂
    · exact h₀ _ (by linarith)
    rcases le_total (pressure (u t) r κ x) (3^κ*H) with hp|hp
    · exact ((part_pressure hf hr.1 hk' x e θ).trans hp).trans
        ((le_add_of_nonneg_right (show 0 ≤ (2:ℝ)^κ by positivity)).trans
          (le_add_of_nonneg_left (hn r hr.1)))
    have h₃ := ih _ (left_mem_Icc.mpr h₂)
    have h₄ := (part_le hf hk' hr.1 x e θ).trans (mul_le_mul_of_nonneg_left
      (h.annulus ht hf hk' hz hv hθ hr.1 hp e) (Real.rpow_nonneg hr.1.le _))
    have h₅ := mul_le_mul_of_nonneg_right hc (weight_nn hf hr.1 x κ)
    have h₆ := mul_le_mul_of_nonneg_left (spend hf hr.1 hk hu x) hd
    unfold E at *
    unfold weight at h₅ h₆
    linarith only [h₃,h₄,h₅,h₆]
  intro r hr
  rcases le_total r 1 with h₂|h₂
  · exact h₁ _ ⟨hr,h₂⟩
  exact h₀ _ (by linarith)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
