import FengWangKac.BoltzmannThermalTailMedium

/-! # Global existence and propagation under a high-density distribution bound and small entropy -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
open HighTail (index index_mem)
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
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}

theorem Guard.all (h : Guard b γ ν₀ l R B K P X V₀ N₀ n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hf : Datum f C a L)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀))
    (hi : Decay f P (X/2^P)) (hN : moment (2*(n+6)) f ≤ N₀)
    (hT : 0 < τ) (hV : 1 ≤ V₀) (ha : (thermalScale τ)^(P-1) ≤ X)
    (he : velocityEntropy f (thermal τ w) ≤ (V₀^(1-P))^2/2) :
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      (∀ t ≥ 0, u t =ᵐ[volume] q t) ∧ ∀ t ≥ 0, Decay (q t) P X := by
  have hv := zero_lt_one.trans_le hV
  have hm (T) (h₀ : 0 < T) : Solvable b γ f T ∧ ∀ t ∈ Icc 0 T, Decay (u t) P X := by
    refine h.through hl hb hf hg hd hc hp hi hN h₀ ?_
    intro r c C' a' A L' q _ hq hi'
    refine Or.inr (fun t ht M hM hh => medium h.power h.level hT ha
      (hl.density _ ht.1) (w := w) ?_ hM hh)
    have hd' := Damping.remain_near hq hb.folded S.soft hT
      (by positivity : 0 < V₀^(1-P)) (left_mem_Icc.mpr hq.time)
      (w := w) (by rwa [hi']) ht
    refine le_trans (le_of_eq ?_) hd'
    apply integral_congr_ae
    filter_upwards [hl.agreement hq hi' ht] with v hv'
    rw [hv']
  have hc' : ∀ T > (0:ℝ), ∃ M, Ceiling u T M := by
    intro T h₀
    obtain ⟨q,_,K,_,_,_,h₁,hq⟩ := (hm T h₀).1
    refine ⟨K,?_⟩
    unfold Ceiling
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hl.agreement hq h₁ ht] with v hv'
    exact hv'.trans_le ((hq.slice _ ht).bounds.upper_const _)
  obtain ⟨q,hq,hq',he'⟩ := hl.global_of_ceilings hf hb hg hd hc'
  refine ⟨q,hq,hq',he',fun t ht => decay_eq (he' t ht) ?_⟩
  exact (hm (t+1) (by positivity)).2 _ ⟨ht,(lt_add_one t).le⟩

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
