import FengWangKac.BoltzmannLandingBackward

/-! # A pressure threshold for the lower order terms and the exterior loss -/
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

def response (l D G ν₀ κ B : ℝ) := cost l D ν₀ / 16 * (1+G*2^κ*B)

structure Margin (l D G ν₀ κ B X : ℝ) : Prop where
  base : 16 ≤ X
  fee : netCost D G ν₀ ≤ damp l ν₀/2 * X
  shell : 1 + response l D G ν₀ κ B ≤ damp l ν₀/4 * X

theorem margin (hl : 0 < l) (D G ν₀ κ B : ℝ) : ∃ X, Margin l D G ν₀ κ B X := by
  have hp := damp_pos hl ν₀
  let x := netCost D G ν₀ / (damp l ν₀/2)
  let y := (1+response l D G ν₀ κ B) / (damp l ν₀/4)
  refine ⟨max 16 (max x y),le_max_left _ _,?_,?_⟩
  · exact (div_le_iff₀' (by positivity : 0 < damp l ν₀/2)).mp
      ((le_max_left x y).trans (le_max_right _ _))
  exact (div_le_iff₀' (by positivity : 0 < damp l ν₀/4)).mp
    ((le_max_right x y).trans (le_max_right _ _))

def nearPrice (γ G ν₀ κ K J : ℝ) := nearRate γ G ν₀ κ K J * (17*J^4)^4

structure High (γ G ν₀ κ K J A P : ℝ) : Prop where
  pos : 0 < P
  fixed : Landing.fixed γ G ν₀ κ K A ≤ P
  price : nearPrice γ G ν₀ κ K J ≤ P/J^2

theorem response_bound (hl : 0 < l) (hD : 0 < D) (hG : 1 ≤ G) (hj : 0 < J)
    (hr : 0 < r) (hA : 0 < A) (hR : R = A*(J*r)) (hP : High γ G ν₀ κ K J A P)
    (hp : U ≤ B*P) :
    (J*r)^ν₀ * factor l D ν₀ J * rate γ G ν₀ κ K R (J*r) U ≤
      response l D G ν₀ κ B * (P/J^2) := by
  rw [mul_comm ((J*r)^ν₀),mul_assoc,scaled_rate (mul_pos hj hr) hA hR]
  refine (mul_le_mul_of_nonneg_left (add_le_add hP.fixed
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ G*2^κ)))
    (factor_pos hl hD hj ν₀).le).trans_eq ?_
  unfold factor response
  ring

theorem near_nn (hG : 1 ≤ G) (hK : 1 ≤ K) (hν : ν₀ < 1)
    (he : κ = -(γ+ν₀)) (hj : 0 < J) : 0 ≤ nearRate γ G ν₀ κ K J := by
  have hi := invCost_nn (by linarith : 0 ≤ K) (by linarith : -(γ+1) < κ)
  unfold nearRate
  positivity

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
