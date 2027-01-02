import FengWangKac.BoltzmannRadialPressurePair

/-! # Equivariance of the full reflected Boltzmann operator -/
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

theorem flux_move (o : Velocity) (O : Orthogonal) (p : Pair) (σ : Direction) :
    Decay.flux (full b γ) f g (pairMove o O p) (turn O σ) =
      Decay.flux (full b γ) (f ∘ move o O) (g ∘ move o O) p σ := by
  by_cases hp : Boltzmann.speed p = 0
  · simp only [Decay.flux,full,isotropic,speed_move,hp,↓reduceIte,zero_mul]
  have hc : cosine (pairMove o O p) (turn O σ) = cosine p σ := by
    rw [cosine,incoming_move _ _ hp]
    exact dot_move O (incoming p) σ
  rw [Decay.flux,Decay.flux,full_eq (by rw [speed_move]; exact hp),full_eq hp,hc,speed_move,
    mirrorSum,mirrorSum,incoming_move _ _ hp,mirror_move,outgoing_move,outgoing_move]
  rfl

theorem paired_move (o : Velocity) (O : Orthogonal) (p : Pair) :
    Decay.paired (full b γ) f g (pairMove o O p) =
      Decay.paired (full b γ) (f ∘ move o O) (g ∘ move o O) p := by
  rw [Decay.paired,Decay.paired,← (turn_preserving O).integral_comp'
    (Decay.flux (full b γ) f g (pairMove o O p))]
  simp only [flux_move]

theorem collision_move (hf : Measurable f) (hg : Measurable g) (o : Velocity)
    (O : Orthogonal) (v : Velocity) :
    Decay.collision (full b γ) f g (move o O v) =
      Decay.collision (full b γ) (f ∘ move o O) (g ∘ move o O) v := by
  have hp := move_measure O o
  have hm : Measurable (fun w => Decay.paired (full b γ) f g (move o O v,w)) :=
    (paired_meas _ hf hg).comp (measurable_const.prodMk measurable_id)
  have he := integral_map (μ := volume) hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at he
  rw [Decay.collision,Decay.collision,he]
  exact integral_congr_ae (ae_of_all _ fun w => paired_move o O (v,w))

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
