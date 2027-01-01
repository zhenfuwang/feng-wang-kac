import FengWangKac.BoltzmannLogMorreyAdvance

/-! # Closing the critical estimates at a possible first singular time -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

structure StateAt (f g : Velocity → ℝ) (κ a B δ ε : ℝ) (n : ℕ) : Prop where
  pressure : AllCuts f κ B
  near : velocityL1 f g ≤ δ
  caps : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε n

theorem close_state (hl : S.Limit φ u) (hT : 0 < T) (hk : 0 < κ)
    (hg : Integrable g)
    (h : ∀ t ∈ Ioo (0:ℝ) T, StateAt (u t) g κ a B δ ε n) :
    StateAt (u T) g κ a B δ ε n := by
  have hc (F₀ : ℝ → ℝ) (hF : LipschitzOnWith ⟨S.modulus,S.modulus_pos.le⟩ F₀ (Ici 0)) :
      Tendsto F₀ (𝓝[<] T) (𝓝 (F₀ T)) :=
    (hF.continuousOn.continuousAt (Ici_mem_nhds hT)).tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (0:ℝ) T := Ioo_mem_nhdsLT hT
  constructor
  · intro r hr x
    have hp := ((pressure_lip hl hk hr x).continuousOn.continuousAt
      (Ici_mem_nhds hT)).tendsto
    exact le_of_tendsto (hp.mono_left nhdsWithin_le_nhds)
      (he.mono fun t ht => (h t ht).pressure r hr x)
  · refine le_of_tendsto (hc (fun t => velocityL1 (u t) g) ?_) (he.mono fun t ht => (h t ht).near)
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    have hi := (hl.density _ ht).integrable
    have hj := (hl.density _ hs).integrable
    rw [← dist_embed hi hg,← dist_embed hj hg,Real.dist_eq,Real.dist_eq]
    exact (abs_dist_sub_le _ _ _).trans ((dist_embed hi hj).trans_le (hl.lipschitz ht hs))
  intro r hr x
  have hs := hc (fun t => sample (CapMass.cap r) (u t) x) (by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s ht'
    rw [Real.dist_eq,Real.dist_eq]
    exact ((CapMass.probe_cap hr.1).sample_dist (hl.density _ ht) (hl.density _ ht') x).trans
      (hl.lipschitz ht ht'))
  exact le_of_tendsto (hs.const_mul ((1+‖x‖)^n))
    (he.mono fun t ht => (h t ht).caps r hr x)

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
