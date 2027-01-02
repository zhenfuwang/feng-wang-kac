import FengWangKac.BoltzmannRadialPressureShift
import FengWangKac.BoltzmannAppendixRegularPath

/-! # Covariance of the incoming direction and the reflected collision pair about any center -/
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

open Decay

def pairMove (o : Velocity) (O : Orthogonal) (p : Pair) :=
  (move o O p.1, move o O p.2)

theorem rel_move (o : Velocity) (O : Orthogonal) (p : Pair) :
    relative (pairMove o O p) = O (relative p) := by
  simp only [relative,pairMove,move,map_sub]
  abel

theorem speed_move (o : Velocity) (O : Orthogonal) (p : Pair) :
    Boltzmann.speed (pairMove o O p) = Boltzmann.speed p := by
  rw [Boltzmann.speed,Boltzmann.speed,rel_move,O.norm_map]

theorem incoming_move (o : Velocity) (O : Orthogonal) (hp : Boltzmann.speed p ≠ 0) :
    incoming (pairMove o O p) = turn O (incoming p) := by
  apply Subtype.ext
  change (incoming (pairMove o O p):Velocity) = O (incoming p)
  rw [incoming_eq (by rw [speed_move]; exact hp),speed_move,rel_move,incoming_eq hp,map_smul]

theorem dot_move (O : Orthogonal) (e σ : Direction) :
    dot (turn O e) (turn O σ) = dot e σ :=
  O.inner_map_map _ _

theorem mirror_move (O : Orthogonal) (e σ : Direction) :
    mirror (turn O e) (turn O σ) = turn O (mirror e σ) := by
  apply Subtype.ext
  change (mirror (turn O e) (turn O σ):Velocity) = O (mirror e σ)
  rw [mirror_vec,mirror_vec,dot_move,map_sub,map_smul]
  rfl

theorem outgoing_move (o : Velocity) (O : Orthogonal) (p : Pair) (σ : Direction) :
    outgoing (pairMove o O p) (turn O σ) = pairMove o O (outgoing p σ) := by
  rw [outgoing,speed_move,outgoing]
  have ht : (turn O σ:Velocity) = O σ := rfl
  simp only [pairMove,assemble,Boltzmann.center,move,map_add,map_sub,map_smul,ht]
  apply Prod.ext <;> dsimp <;> module

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
