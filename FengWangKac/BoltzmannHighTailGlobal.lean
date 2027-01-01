import FengWangKac.BoltzmannHighTailCriterion
import FengWangKac.BoltzmannLeftPeakGlobal

/-! # Distribution tests for global classical solutions and uniform entropic chaos -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace HighTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ T > (0:ℝ), ∃ p₀ : ℝ, 1 < p₀*index γ ∧ Test u T (-γ-2) p₀) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rw [← LeftPeak.global_iff hl hf hb hg hd hc]
  constructor
  · intro h t ht
    obtain ⟨p,hp,hh⟩ := h t ht
    exact LeftPeak.regular ((test_iff hl hb hc ht hp).mp hh) _
  intro h t ht
  have hs := not_not.mp ((LeftPeak.type_iff hl hb hc ht).not.mp (h t ht))
  have hp : 1 < 2/index γ*index γ := by
    rw [div_mul_cancel₀ _ (index_mem S.soft).1.ne']
    norm_num
  exact ⟨_,hp,(test_iff hl hb hc ht hp).mpr hs⟩

theorem uniform_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      ∃ p₀ : ℝ, 1 < p₀*index γ ∧ Test u T (-γ-2) p₀) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  refine LeftPeak.uniform_chaos hl hf hb hg hd hc (fun t ht hp => ?_)
  obtain ⟨p,hq,hh⟩ := h t ht hp
  exact LeftPeak.regular ((test_iff hl hb hc ht hq).mp hh) _

theorem failure (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) ∧
      ∀ p₀ : ℝ, 1 < p₀*index γ → ∀ U < T,
        Tendsto (fun δ => volume.real (bad u T U (-γ-2) p₀ δ)/δ) (𝓝[>] 0) atTop := by
  obtain ⟨T,hT,hs,_,hp,_⟩ := LeftPeak.loss_of_chaos hl hf hb hg hd hc hn
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  exact ⟨T,hT,hp,fun _ hq _ hU => divergence hl hb P₂ hc hT
    ((LeftPeak.type_iff hl hb hc hT).mp hs) hq hU⟩

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
