import FengWangKac.BoltzmannCriticalMissGridLevel

/-! # A single excess integral at each sampled lag characterizes regularity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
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
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

variable {G : Set ℝ}

def Sampled (u : ℝ → Velocity → ℝ) (T P θ e H c : ℝ) (G : Set ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∃ N > (0:ℝ), ∃ᶠ X : ℝ in atTop, ∀ r ∈ G, r ∈ Ioo (0:ℝ) δ →
    let L := level H θ e X r
    N ≤ L → tail L (u (T-r)) ≤ c*X*L^(1-P)

theorem regular_sampled (hl : S.Limit φ u) (ht : 0 < T)
    (h : LocallyBounded u T) (hc : 0 < c) (P θ e H : ℝ) (G : Set ℝ) :
    Sampled u T P θ e H c G := by
  obtain ⟨d,hd,M,hM,hb⟩ := h
  refine ⟨min d T,lt_min hd ht,M,hM,Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop 0] with X hX r _ hr
  intro L hL
  have hL' := hM.trans_le hL
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hr.2
  have ht' : T-r ∈ Metric.ball T d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hr.1,h₁]
  have hz : tail L (u (T-r)) = 0 := by
    apply (Superlevel.tail_zero (hl.density _ (sub_nonneg.mpr h₂.le)) hL').mpr
    filter_upwards [hb _ ht'] with v hv
    exact hv.trans hL
  rw [hz]
  positivity

theorem sampled_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3)
    (hB : 1 ≤ B) :
    ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ G, Covers G B → ∀ T > (0:ℝ),
      Sampled u T P (index γ) (P*ν₀/3) H c G ↔ LocallyBounded u T := by
  obtain ⟨H,hH,c,hc',hh⟩ := sample_level hl hb hc hp he hB
  refine ⟨H,hH,c,hc',fun G hg T ht =>
    ⟨?_,fun h => regular_sampled hl ht h hc' _ _ _ _ _⟩⟩
  rintro ⟨δ,hδ,N,hN,h⟩
  by_contra hs
  obtain ⟨X,hX,r,hr,hr',hL,hm⟩ := (h.and_eventually (hh G hg T ht hs δ hδ N hN)).exists
  exact hm.not_ge (hX r hr hr' hL)

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
