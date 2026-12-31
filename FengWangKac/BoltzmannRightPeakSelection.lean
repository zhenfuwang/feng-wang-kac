import FengWangKac.BoltzmannRightPeakWindow

/-! # An improved height cost at every excessively large normalized mass -/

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

def rate (b : Angular) (f : Velocity → ℝ) (P₂ : Powers γ ν₀ A) :=
  relativeCost b (localPrice f A P₂.q) P₂

theorem rate_nn (b : Angular) (f : Velocity → ℝ) (P₂ : Powers γ ν₀ A) :
    0 ≤ rate b f P₂ := relative_nn b (localPrice_pos _ _ _) _

theorem selection_max (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (P₂ : Powers γ ν₀ A) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : Witness u A s T ε Z₁) (hs : 0 ≤ s)
    (hK : 0 < K) (hε : ε ≤ K) (hε' : ε < small^A*K)
    (hρ : 0 < ρ) (ht : t ∈ Ico s T) (hr : 0 < r)
    (hh : 2*threshold A s T K < ratio P₂ ρ T t r (massRatio f (u t) w r)) :
    ∃ τ ∈ Ico s T, ∃ R ∈ Ioo (0:ℝ) 1, ∃ v, ∃ X ∈ Ioc (0:ℝ) 1,
      X = massRatio f (u τ) v R ∧ threshold A s T K < ratio P₂ ρ T τ R X ∧
      Almost P₂ f u ρ s T τ R X ∧ 1/4 < rate b f P₂*K*X^(P₂.q-A) := by
  obtain ⟨τ,hτ,R,hR,v,hv,hmax⟩ := RightPeak.choose hl P₂ hs hρ ht hr hh
  let X := massRatio f (u τ) v R
  have hx := ratio_bounds hl (hs.trans hτ.1) hR v
  obtain ⟨hX,hR',hz⟩ := room P₂ hK hτ hR hx hv
  refine ⟨τ,hτ,R,⟨hR,hR'⟩,v,X,⟨hX,hx.2⟩,rfl,hv,hmax,lt_of_not_ge fun hlt => ?_⟩
  have hT : τ+K*(R/X)^A ≤ T := by
    change 2*(K*(R/X)^A) ≤ T-τ at hz
    linarith only [hz,hτ.2]
  refine exclude hl hf P₂ hb h hs hτ.1 hR ⟨hX,hx.2⟩ (localPrice_ge f A P₂.q)
    hK hε hε' hT (hmax.window hl hf hs hρ hτ hR hX (by rw [add_sub_cancel_left]; exact hz) v)
    ?_ hlt
  rw [ratio_id f (u τ) v hR]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hX.le (unit_one f)) (sq_nonneg _)

theorem selection (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (P₂ : Powers γ ν₀ A) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : Witness u A s T ε Z₁) (hs : 0 ≤ s)
    (hK : 0 < K) (hε : ε ≤ K) (hε' : ε < small^A*K)
    (hρ : 0 < ρ) (ht : t ∈ Ico s T) (hr : 0 < r)
    (hh : 2*threshold A s T K < ratio P₂ ρ T t r (massRatio f (u t) w r)) :
    ∃ τ ∈ Ico s T, ∃ R ∈ Ioo (0:ℝ) 1, ∃ v, ∃ X ∈ Ioc (0:ℝ) 1,
      X = massRatio f (u τ) v R ∧ threshold A s T K < ratio P₂ ρ T τ R X ∧
      1/4 < rate b f P₂*K*X^(P₂.q-A) := by
  obtain ⟨τ,hτ,R,hR,v,X,hX,hx,hv,_,hi⟩ :=
    selection_max hl hf P₂ hb h hs hK hε hε' hρ ht hr hh
  exact ⟨τ,hτ,R,hR,v,X,hX,hx,hv,hi⟩

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
