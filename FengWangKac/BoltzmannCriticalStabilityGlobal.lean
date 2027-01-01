import FengWangKac.BoltzmannCriticalStabilityContinue
import FengWangKac.BoltzmannLogMorreyGlobal

/-! # Global critical stability from control on each stopped path -/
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
namespace CriticalStability
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}

theorem Stable.global (h : Stable b γ ν₀ κ I B N M R ε₀ V ε δ n₁ n₂ q₀)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hf : Datum f C a₁ L)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hp : AllCuts f κ I) (hi : ∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁)
    (hm : moment (2*(n₂+6)) f ≤ N) (hv : velocityL1 f (q₀ 0) ≤ δ) :
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a₁ L q (particles hf.slice hb.folded S.soft) ∧
      (∀ t ≥ 0, u t =ᵐ[volume] q t) ∧
      (∀ t ≥ 0, velocityL1 (q t) (q₀ t) ≤ ε ∧ moment (2*(n₂+6)) (q t) ≤ M ∧
        ∀ x, Expected volume (Interior.kernel (q t) x κ) B) ∧
      ∀ t > 0, ∀ v, q t v ≤ SharpCooling.upper ν₀ κ V t := by
  have hs := h.solvable hl hb hf hg hd he hk hp hi hm hv
  have hc' : ∀ T > (0:ℝ), ∃ M, Ceiling u T M := by
    intro T h₀
    obtain ⟨q,_,K,_,_,_,h₁,hq⟩ := hs T h₀
    refine ⟨K,?_⟩
    unfold Ceiling
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hl.agreement hq h₁ ht] with v hv'
    exact hv'.trans_le ((hq.slice _ ht).bounds.upper_const _)
  obtain ⟨q,hq,hq',heq'⟩ := hl.global_of_ceilings hf hb hg hd hc'
  refine ⟨q,hq,hq',heq',?_,?_⟩
  · intro t ht
    obtain ⟨_,_,_,_,hu⟩ := hq'.solution t ht
    obtain ⟨hz,hv'⟩ := h hl hu hq'.initial hp hi hm hv
    have ht' := right_mem_Icc.mpr ht
    exact ⟨hv' _ ht',hz.moments _ ht',fun x => (hz.pressure t ht').expected
      (SharpCooling.density (hu.slice _ ht')) (by linarith) x⟩
  intro t ht
  obtain ⟨_,_,_,_,hu⟩ := hq'.solution t ht.le
  exact (h hl hu hq'.initial hp hi hm hv).1.smoothing _ ⟨ht,le_rfl⟩

end CriticalStability
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
