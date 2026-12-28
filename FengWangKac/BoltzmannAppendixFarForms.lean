import FengWangKac.BoltzmannAppendixCloseErrors

/-! # Uniform far-angle estimates for both contact integrands -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

def sharedCost (c C s A : ℝ) := radialCost (jetScale c C s A) (threshold c C s A)

def farSlopeCost (c C s A ζ : ℝ) :=
  farPrice c C s A ζ (sharedCost c C s A) (12*(jetScale c C s A)^2)

def farBendCost (c C s A ζ : ℝ) :=
  farPrice c C s A ζ (sharedCost c C s A) (67*jetScale c C s A + 12*(jetScale c C s A)^2)

theorem sharedCost_nonneg (hw : Weight f c C s A) : 0 ≤ sharedCost c C s A :=
  radialCost_nonneg (zero_le_one.trans (scale_one hw)) (zero_le_two.trans (threshold_lower hw))

theorem farSlopeCost_nonneg (hw : Weight f c C s A) (ζ : ℝ) : 0 ≤ farSlopeCost c C s A ζ :=
  farPrice_nonneg hw.bounds.decay (sharedCost_nonneg hw) _ _ _ _ _

theorem farBendCost_nonneg (hw : Weight f c C s A) (ζ : ℝ) : 0 ≤ farBendCost c C s A ζ :=
  farPrice_nonneg hw.bounds.decay (sharedCost_nonneg hw) _ _ _ _ _

theorem Site.far_first (h : Site v z₀ θ) (hγ : VerySoft γ) (hw : Weight f c C s A)
    (hz : 0 < ζ) (hr : Far ζ θ v) (ha : SlopeTouch f C s K v ξ) :
    firstForm f γ K v ξ θ z₀ ≤ farSlopeCost c C s A ζ * allowance v θ z₀ := by
  have hk := zero_lt_one.trans_le ha.one
  refine h.far_bound (K := K) hw hz hr (sharedCost_nonneg hw)
    (by positivity : 0 ≤ 12*jetScale c C s A ^ 2)
    (fun hd => h.first_dominated hγ hw hd (zero_le_two.trans (threshold_lower hw)) ha) ?_
  intro hd
  have hf := h.close hw ha.cap ha.one hd
  exact ⟨hf,h.small_form hw hf (H := firstBracket f K θ z₀.2 v (post v z₀ θ) (other v z₀ θ) ξ)
    (X := firstError f γ K v ξ θ z₀) rfl (first_principal hw ha h.angle _ _ _)
    (hf.first_error h hγ hw (score_size hw ha.cap hk.le) hk ha.unit)⟩

theorem Site.far_second (h : Site v z₀ θ) (hγ : VerySoft γ) (hw : Weight f c C s A)
    (hz : 0 < ζ) (hr : Far ζ θ v) (ha : BendTouch f C s K v ξ η) :
    secondForm f γ K v ξ η θ z₀ ≤ farBendCost c C s A ζ * allowance v θ z₀ := by
  have hk := zero_lt_one.trans_le ha.one
  have hl := zero_le_one.trans (scale_one hw)
  refine h.far_bound (K := K) hw hz hr (sharedCost_nonneg hw)
    (by positivity : 0 ≤ 67*jetScale c C s A + 12*jetScale c C s A ^ 2)
    (fun hd => h.second_dominated hγ hw hd ha) ?_
  intro hd
  have hf := h.close hw ha.gradient ha.one hd
  exact ⟨hf,h.small_form hw hf (H := secondBracket f K θ z₀.2 v (post v z₀ θ) (other v z₀ θ) ξ η)
    (X := secondError f γ K v ξ η θ z₀) rfl (second_principal hw ha h.angle _ _ _)
    (hf.second_error h hγ hw (score_size hw ha.gradient hk.le)
      (jet_control hw ha.gradient ha.cap ha.one) hk ha.left ha.right)⟩

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
