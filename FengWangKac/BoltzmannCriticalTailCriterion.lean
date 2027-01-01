import FengWangKac.BoltzmannCriticalTailPowers

/-! # Regularity at a time characterized by critical tails on shrinking intervals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}

theorem from_local (h : LocallyBounded u T) (P : ℝ) (ha : 0 < a)
    (hδ : 0 < δ) : Small u T P a δ := by
  obtain ⟨d,hd,M,_,hm⟩ := h
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0,
    (tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds hd)] with L hM hL hl
  intro t ht U hu
  have hx := one_pos.trans_le hu
  have hv := hm t (by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [ht.1,ht.2,hl,hd])
  have he : outer L (u t) U =ᵐ[volume] (fun _ => (0:ℝ)) := by
    filter_upwards [hv] with v hv'
    have hh : Superlevel.excess L (u t) v = 0 := max_eq_right (sub_nonpos.mpr (hv'.trans hM))
    by_cases hw : U ≤ bracket v
    · rw [outer,indicator_of_mem (show v ∈ {v | U ≤ bracket v} from hw),hh]
    rw [outer,indicator_of_notMem (show v ∉ {v | U ≤ bracket v} from hw)]
  refine ⟨(integrable_zero _ _ _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_zero]
  positivity

/-- A single positive threshold works at every positive time. -/
theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (ha : 0 < a) (hu : a < P*ν₀/3) :
    ∃ δ > (0:ℝ), ∀ T > (0:ℝ), Small u T P a δ ↔ LocallyBounded u T := by
  obtain ⟨Q,hq,hq',ha'⟩ := order S.soft hc hP he hu
  obtain ⟨R,hR,hr⟩ := ready hl
  obtain ⟨K,hk⟩ := prices γ Q (Fisher.information f) (ha.trans ha')
  obtain ⟨L,δ,hd⟩ := choose b R (4*K) Q ν₀ hb.lower_pos hP
  refine ⟨δ,hd.positive,fun T ht => ⟨?_,fun h => from_local h P ha hd.positive⟩⟩
  intro h
  let H := lagFactor b γ Q K
  obtain ⟨U,hU,h₁,h₂⟩ := h.windows ht ha ha' H
  have hz : Settings b u γ ν₀ l T R K P Q L δ H U (U^(Q-1)) (Fisher.information f) := by
    exact ⟨hP,he,hq',ha.trans ha',hk,hd,rfl,hU,le_rfl,hr,h₁,h₂⟩
  exact hz.regular hl hb hc ht hq

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
