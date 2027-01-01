import FengWangKac.BoltzmannLogMorreyBootstrap
import FengWangKac.BoltzmannMorreyDataContinue

/-! # Global continuation for a critical weighted mass with bounded initial potential -/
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
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing

theorem Setting.solvable (h : Setting b γ κ τ I B N M R a δ ε ε₀ w n n₁ n₂)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hf : Datum f C a₁ L)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hp : AllCuts f κ I) (hi : ∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁)
    (hm : moment (2*(n₂+6)) f ≤ N) (hv : velocityEntropy f (thermal τ w) ≤ δ^2/2) :
    ∀ T > (0:ℝ), Solvable b γ f T := by
  rcases Terminal.lifespan hf hb S.soft with h₀|⟨s,hs⟩
  · exact h₀
  exfalso
  have hκ : κ ∈ Ioo (0:ℝ) 3 := ⟨by linarith,by linarith only [he,hb.exponent.1,S.soft.1]⟩
  have ht (t) (ht : t ∈ Ico (0:ℝ) s) :
      StateAt (u t) (thermal τ w) κ a B δ ε n := by
    obtain ⟨z,hz,hz'⟩ := exists_between ht.2
    obtain ⟨q,_,_,_,_,_,h₁,hq⟩ := (hs.2 z (ht.1.trans_lt hz)).mpr hz'
    exact (h.bootstrap hl hb.folded hκ hq h₁ hp hi hm hv t ⟨ht.1,hz.le⟩).1
  have hT := close_state hl hs.1 hκ.1 (thermal_density h.temperature w).integrable
    (fun _ ht' => ht _ ⟨ht'.1.le,ht'.2⟩)
  obtain ⟨_,j,hj,X,hg'⟩ := h.gain hl hs.1 hp (by
    intro t ht'
    rcases ht'.2.eq_or_lt with h'|h'
    · rw [h']; exact hT
    exact ht t ⟨ht'.1,h'⟩)
  exact CapMass.no_power hl hf hb hg hd he hk hs hj X hg'

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
