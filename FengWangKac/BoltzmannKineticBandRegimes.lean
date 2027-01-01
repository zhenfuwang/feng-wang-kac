import FengWangKac.BoltzmannKineticBandCascade
import FengWangKac.BoltzmannKineticBandCooling

/-! # A common family of critical mass and smoothing estimates across kinetic powers -/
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
namespace KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}

theorem regimes (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ₀ = -(γ₀+ν₀)) (hk : 2 ≤ κ₀) (hU : 1 ≤ U) (hc : 0 < c₀) :
    ∃ n₁ n₂ : ℕ, ∃ ε₀ > (0:ℝ), ∀ N : ℝ, ∃ M : ℝ,
      ∀ ⦃R : ℝ⦄, 0 < R → ∃ a > (0:ℝ), ∃ V ≥ (1:ℝ),
        ∀ ⦃γ κ : ℝ⦄, VerySoft γ → γ₀ ≤ γ → κ = -(γ+ν₀) → 2 ≤ κ →
          Regime b γ ν₀ κ U c₀ N M R a ε₀ V n₁ n₂ := by
  have hκ : κ₀ ∈ Ioo (0:ℝ) 3 := ⟨by linarith,by linarith only [h₀.1,hb.exponent.1,he]⟩
  obtain ⟨n,ε,hε,hcool⟩ := uniform_cooling h₀ hb hκ.2
    (amount_pos hc) (by norm_num : (0:ℝ) < 12) (by linarith : 1 ≤ 128*U)
  obtain ⟨n₁,ε₀,hε₀,ε₁,hε₁,hcarry⟩ :=
    cascade h₀ hb he hk hU hc (lt_min hε zero_lt_one) n
  obtain ⟨n₂,hn₂,hs⟩ := starting hκ hU hε₁ n₁
  refine ⟨n₁,n₂,ε₀,hε₀,?_⟩
  intro N
  obtain ⟨K,hK,hk'⟩ := SpatialMoment.from_growth h₀ n₂ hU N
  let M := N+K+1
  refine ⟨M,?_⟩
  intro R hR
  obtain ⟨a,ha,hR',hsp⟩ := hs M hR
  obtain ⟨V,hV,hv⟩ := hcool ha.1
  refine ⟨a,ha.1,V,hV,?_⟩
  intro γ κ hγ hg he' hk₁
  have hkk : κ ≤ κ₀ := by linarith only [he,hg,he']
  refine ⟨hU,by unfold M; linarith,hc,ha,hR',hV,hn₂,?_,_,_,_,min_le_right _ _,
    hcarry hγ hg he' hk₁,?_,hv hγ hg hk₁ hkk (by linarith) le_rfl (min_le_left _ _)⟩
  · intro T c C a A L q hq hN t ht hG
    have h₂ := (Uniform.moment_le hq.initial (by omega : 0 < 2*(n₂+6))
      (by omega : 2 ≤ 2*(n₂+6))).trans hN
    have h₃ := hk' hb.folded ⟨hg,hγ.2⟩ hq h₂ t ht hG
    unfold M
    linarith only [hN,h₃]
  intro f hd hg' hm x
  exact (hsp hd hg' hm x).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ha.1 (ha.2.trans (by norm_num)) hkk) hε₁.le)

end KineticBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
