import FengWangKac.BoltzmannAppendixCloseVelocity

/-! # Eliminating the singular radial factors in the Gaussian region -/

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

theorem FaintRegion.linear_cancel (hf : FaintRegion f C s v z₀ θ) (h : Site v z₀ θ)
    (hγ : VerySoft γ) (hw : Weight f c C s A) (hg : ScoreSize f (L*√K))
    (hk : 0 ≤ K) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |defect f v z₀ θ * radialOne γ z₀ ξ * slope f v η| ≤
      6*L^2*K * smallMass C s v z₀ := by
  have he := cancel_speed h.radius (hf.defect_first h hw hg) (radialOne_le hγ h.radius hξ)
  have ha := (unit_eval _ hη).trans ((hg.first _).trans
    (mul_le_mul_of_nonneg_left (span_left v z₀) hg.nonneg))
  rw [abs_mul]
  refine (mul_le_mul he ha (abs_nonneg _) ((abs_nonneg _).trans he)).trans_eq ?_
  rw [smallMass]
  linear_combination 6 * L^2 * faint C s (partner v z₀) * spanSize v z₀^2 * sq_sqrt hk

theorem FaintRegion.first_error (hf : FaintRegion f C s v z₀ θ) (h : Site v z₀ θ)
    (hγ : VerySoft γ) (hw : Weight f c C s A) (hg : ScoreSize f (L*√K))
    (hk : 0 < K) (hξ : ‖ξ‖ = 1) :
    |firstError f γ K v ξ θ z₀| ≤ 12*L^2 * smallMass C s v z₀ := by
  rw [firstError,abs_div,abs_of_pos hk,div_le_iff₀ hk]
  rw [show 2 * slope f v ξ * radialOne γ z₀ ξ * defect f v z₀ θ =
    2 * (defect f v z₀ θ * radialOne γ z₀ ξ * slope f v ξ) by ring,abs_mul,abs_of_pos zero_lt_two]
  linarith only [hf.linear_cancel h hγ hw hg hk.le hξ hξ]

theorem FaintRegion.mixed_error (hf : FaintRegion f C s v z₀ θ) (h : Site v z₀ θ)
    (hγ : VerySoft γ) (hw : Weight f c C s A) (hg : ScoreSize f (L*√K))
    (hc : LogControl f (L*K)) (hk : 0 ≤ K) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |mixedError f γ v ξ η θ z₀| ≤ (6*L+6*L^2)*K*smallMass C s v z₀ := by
  have he := cancel_speed h.radius (h.gainOne_sub_bound hw hc hη) (radialOne_le hγ h.radius hξ)
  have hp : |ratio f v z₀ θ| ≤ faint C s (partner v z₀) :=
    (abs_of_pos (show 0 < ratio f v z₀ θ from gainRatio_pos hw _ _ _)).le.trans hf.gain
  have ha := mul_le_mul hp he (abs_nonneg _) (faint_pos _ _ _).le
  rw [← abs_mul] at ha
  have hb := hf.linear_cancel h hγ hw hg hk hξ hη
  rw [mixed_split]
  refine le_trans ?_ (((abs_add_le _ _).trans (add_le_add ha hb)).trans_eq
    (by unfold smallMass; ring))
  exact le_of_eq (congrArg abs (by ring))

theorem FaintRegion.second_error (hf : FaintRegion f C s v z₀ θ) (h : Site v z₀ θ)
    (hγ : VerySoft γ) (hw : Weight f c C s A) (hg : ScoreSize f (L*√K))
    (hc : LogControl f (L*K)) (hk : 0 < K) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |secondError f γ K v ξ η θ z₀| ≤ (67*L+12*L^2)*smallMass C s v z₀ := by
  have hp : |ratio f v z₀ θ| ≤ faint C s (partner v z₀) :=
    (abs_of_pos (show 0 < ratio f v z₀ θ from gainRatio_pos hw _ _ _)).le.trans hf.gain
  have h₀ := mul_le_mul hp (h.acceleration_cancel hw hc hξ hη) (abs_nonneg _) (faint_pos _ _ _).le
  rw [← abs_mul] at h₀
  have h₁ := hf.mixed_error h hγ hw hg hc hk.le hξ hη
  have h₂ := hf.mixed_error h hγ hw hg hc hk.le hη hξ
  have h₃ := cancel_speed (pow_pos h.radius 2) (hf.defect_second h hw hc) (radialTwo_le hγ _ hξ hη)
  rw [mul_comm (defect _ _ _ _)] at h₃
  rw [secondError,abs_div,abs_of_pos hk,div_le_iff₀ hk]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₀ h₁)) h₂)) h₃).trans_eq
      (by unfold smallMass; ring))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
