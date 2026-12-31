import FengWangKac.BoltzmannHSEbkWait

/-! # The available power margins for locally uniform estimates -/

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

def orders (ν₀ : ℝ) (Δ : Layout ν₀) :=
  -Δ.e-3*Δ.d-Δ.d*(Δ.α-(1+2*ν₀))+(Δ.α-2-ν₀)

theorem orders_fit (hν : 0 < ν₀) (hu : ν₀ < 1/2) (Δ : Layout ν₀) :
    2+ν₀ < Δ.α ∧ 15*Δ.δ/4 < orders ν₀ Δ := by
  have hd := Δ.positive.trans (Δ.angular.trans Δ.distant)
  have he := (mul_pos Δ.positive hν).trans Δ.suppress
  have hc : 0 < Δ.c := by
    by_contra! hn
    linarith [Δ.positive,Δ.near,mul_nonpos_of_nonpos_of_nonneg hn
      (show 0 ≤ 1-ν₀ by linarith)]
  have h₁ := mul_pos hc (show 0 < 1+2*ν₀ by linarith)
  have h₂ := mul_pos hd Δ.gain.1
  constructor
  · linarith only [Δ.localized,Δ.positive,h₁,h₂,he,hd]
  unfold orders
  linarith only [Δ.localized,h₁,mul_pos hd (show 0 < 1+2*ν₀ by linarith)]

theorem amount_power (Δ : Layout ν₀) (M : ℝ) :
    Power (fun r => amount M Δ.α ν₀ (Δ.range r) r)
      (-Δ.d*(Δ.α-(1+2*ν₀))+(Δ.α-2-ν₀)) := by
  let V := invCost M Δ.α (1+2*ν₀)
  refine ⟨V * 17^(Δ.α-(1+2*ν₀)),fun r hr => ?_⟩
  dsimp only [amount,Layout.range,V]
  rw [Real.mul_rpow (by norm_num) (by positivity : 0 ≤ r^(-Δ.d))]
  conv_rhs => rw [Real.rpow_add hr,Real.rpow_mul hr.le]
  ring

theorem spent_low (hν : 0 < ν₀) (hu : ν₀ < 1/2) (Δ : Layout ν₀) (M G : ℝ) :
    LowerOrder (fun r => Δ.wait r *
      (near_cost (Δ.range r) G * amount M Δ.α ν₀ (Δ.range r) r))
      (15*Δ.δ/4) := by
  have he := (orders_fit hν hu Δ).2
  unfold orders at he
  exact ((Power.base (-Δ.e)).mul ((Δ.power_near G).mul
    (amount_power Δ M))).small (by linarith)

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
