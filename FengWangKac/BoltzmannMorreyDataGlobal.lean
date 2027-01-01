import FengWangKac.BoltzmannMorreyDataContinue

/-! # Global regularity, relaxation and quantitative chaos near a thermal state -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

variable {π₁ : Powers κ ν₀ j}
namespace MorreyData
open Frozen.Portion
open Relaxation
variable {N₀ N₁ X₂ C₂ M₀ M₁ B₁ a₁ c₁ L₁ H₁ T₁ U₁ V₁ Z₀ : ℝ} {u₀ : ℝ → Velocity → ℝ} {k k₁ k₂ : ℕ}
open Partial Partial.Smoothing

theorem Stable.global (h : Stable b γ j τ W N₀ X η M w n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hf : Datum f C a L)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hκ : 2 ≤ -(γ+ν₀)) (hj : -(γ+ν₀) < j)
    (hi : Growth f 0 W j) (hN : moment (2*(n+6)) f ≤ N₀)
    (hv : velocityEntropy f (thermal τ w) ≤ η) :
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      (∀ t ≥ 0, u t =ᵐ[volume] q t) ∧
        ∀ t ≥ 0, Growth (q t) 0 X j ∧ moment (2*(n+6)) (q t) ≤ M := by
  have hs := h.solvable hl hb hf hg hd hκ hj hi hN hv
  have hc' : ∀ T > (0:ℝ), ∃ M, Ceiling u T M := by
    intro T h₀
    obtain ⟨q,_,K,_,_,_,h₁,hq⟩ := hs T h₀
    refine ⟨K,?_⟩
    unfold Ceiling
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hl.agreement hq h₁ ht] with v hv'
    exact hv'.trans_le ((hq.slice _ ht).bounds.upper_const _)
  obtain ⟨q,hq,hq',he⟩ := hl.global_of_ceilings hf hb hg hd hc'
  refine ⟨q,hq,hq',he,?_⟩
  intro t ht
  obtain ⟨_,_,_,_,hu⟩ := hq'.solution t ht
  obtain ⟨hz,hm⟩ := h hl hu hq'.initial hi hN hv t (right_mem_Icc.mpr ht)
  exact ⟨growth_congr hz (he t ht),hm⟩

end MorreyData
end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
