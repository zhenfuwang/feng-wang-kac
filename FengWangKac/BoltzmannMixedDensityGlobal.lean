import FengWangKac.BoltzmannMixedDensityCriterion

/-! # Quantitative convergence and uniform entropy chaos from local superlevel volume tests -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace MixedDensity
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch Superlevel FisherRate

open Sharp.Sobolev Comparison.GradientChaos

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hp : 1 < P) (hq : 0 < q) (htq : 1 < P*q)
    (ha : index γ ν₀ P q ∈ Ico (0:ℝ) 2) :
    (∀ T > (0:ℝ), Test u T P (index γ ν₀ P q) q) ↔
    ∃ g, GlobalClassical b γ g ∧ Conclusions b γ f C A L g (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] g t := by
  rw [← LeftPeak.global_iff hl hf hb hg hd hc]
  constructor
  · intro h t ht
    exact LeftPeak.regular ((criterion hl hb hc ht hp hq htq ha).mp (h t ht)) _
  intro h t ht
  exact (criterion hl hb hc ht hp hq htq ha).mpr (not_not.mp ((LeftPeak.type_iff hl hb hc ht).not.mp (h t ht)))

/-- The two exponents can depend on the endpoint. The
estimate is only needed on intervals where pointwise chaos already holds. -/
theorem uniform_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      ∃ P > (1:ℝ), ∃ q > (0:ℝ), 1 < P*q ∧ index γ ν₀ P q ∈ Ico (0:ℝ) 2 ∧
        Test u T P (index γ ν₀ P q) q) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  refine LeftPeak.uniform_chaos hl hf hb hg hd hc (fun t ht he => ?_)
  obtain ⟨P,hp,q,hq,htq,ha,hq'⟩ := h t ht he
  exact LeftPeak.regular ((criterion hl hb hc ht hp hq htq ha).mp hq') _

end MixedDensity
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
