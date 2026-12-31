import FengWangKac.BoltzmannRightPeakRoom

/-! # Selecting one nearly maximal weighted mass on a whole interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

def Almost (P₂ : Powers γ ν₀ A) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ)
    (ρ s T t r X : ℝ) :=
  ∀ τ ∈ Ico s T, ∀ R > 0, ∀ w,
    ratio P₂ ρ T τ R (massRatio f (u τ) w R) ≤ 2*ratio P₂ ρ T t r X

theorem choose (hl : S.Limit φ u) (P₂ : Powers γ ν₀ A) (hs : 0 ≤ s)
    (hρ : 0 < ρ) (ht : t ∈ Ico s T) (hr : 0 < r)
    (h : 2*threshold A s T K < ratio P₂ ρ T t r (massRatio f (u t) w r)) :
    ∃ τ ∈ Ico s T, ∃ R > 0, ∃ v,
      threshold A s T K < ratio P₂ ρ T τ R (massRatio f (u τ) v R) ∧
      Almost P₂ f u ρ s T τ R (massRatio f (u τ) v R) := by
  let E := {x : ℝ | ∃ τ ∈ Ico s T, ∃ R > 0, ∃ v,
    x = ratio P₂ ρ T τ R (massRatio f (u τ) v R)}
  have he : ratio P₂ ρ T t r (massRatio f (u t) w r) ∈ E := ⟨t,ht,r,hr,w,rfl⟩
  have hb : BddAbove E := by
    refine ⟨duration A T s / ρ^P₂.p,?_⟩
    rintro _ ⟨τ,hτ,R,hR,v,rfl⟩
    exact ratio_bound P₂ hρ hτ (ratio_bounds hl (hs.trans hτ.1) hR v)
  have hh := h.trans_le (le_csSup hb he)
  have hp : 0 < sSup E := lt_trans
    (mul_pos two_pos (threshold_pos (ht.1.trans_lt ht.2) _ _)) hh
  obtain ⟨x,⟨τ,hτ,R,hR,v,hv⟩,hx⟩ := exists_lt_of_lt_csSup
    (show E.Nonempty from ⟨_,he⟩) (half_lt_self hp)
  subst x
  refine ⟨τ,hτ,R,hR,v,by linarith only [hx,hh],fun t' ht' r' hr' w' => ?_⟩
  exact (le_csSup hb (show ratio P₂ ρ T t' r' (massRatio f (u t') w' r') ∈ E from
    ⟨t',ht',r',hr',w',rfl⟩)).trans (by linarith only [hx])

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
