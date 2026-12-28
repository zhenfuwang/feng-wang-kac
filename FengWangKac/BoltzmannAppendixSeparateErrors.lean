import FengWangKac.BoltzmannAppendixSeparated

/-! # Cancellation of radial factors above the relative-speed threshold -/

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

def totalGain (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  ratio f v x θ + f (partner v x)

theorem total_bounds (hw : Weight f c C s A) (v : Velocity) (x : Spin) (θ : ℝ) :
    |ratio f v x θ| ≤ totalGain f v x θ ∧ |f (partner v x)| ≤ totalGain f v x θ ∧
      |defect f v x θ| ≤ totalGain f v x θ := by
  have hr : 0 < ratio f v x θ := gainRatio_pos hw _ _ _
  have hp := hw.pos (partner v x)
  rw [abs_of_pos hr,abs_of_pos hp,totalGain,defect]
  exact ⟨le_add_of_nonneg_right hp.le,le_add_of_nonneg_left hr.le,
    by simpa only [abs_of_pos hr,abs_of_pos hp] using abs_sub (ratio f v x θ) (f (partner v x))⟩

theorem total_nonneg (hw : Weight f c C s A) (v : Velocity) (x : Spin) (θ : ℝ) :
    0 ≤ totalGain f v x θ := (abs_nonneg _).trans (total_bounds hw v x θ).1

theorem cancel_speed {p q : ℝ} (hr : 0 < r) (hp : |p| ≤ L*r) (hq : |q| ≤ M/r) :
    |p*q| ≤ L*M := by
  rw [abs_mul]
  exact (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)).trans_eq
    (by field_simp)

theorem Site.first_error (h : Site v z₀ θ) (hγ : VerySoft γ) (hw : Weight f c C s A)
    (hd : Separated v z₀ K D₀) (hk : 0 < K) (hg : ScoreSize f (L*√K))
    (hξ : ‖ξ‖ = 1) :
    |firstError f γ K v ξ θ z₀| ≤ 6*(L*D₀)*totalGain f v z₀ θ := by
  have he := (unit_eval _ hξ).trans (hd.value hg hk.le (span_left v z₀))
  have hh := cancel_speed h.radius he (radialOne_le hγ h.radius hξ)
  rw [firstError,abs_div,abs_of_pos hk,div_le_iff₀ hk,mul_assoc 2,mul_assoc 2,abs_mul,abs_mul (_ * _) (defect _ _ _ _),
    abs_of_pos zero_lt_two]
  have ht := (total_bounds hw v z₀ θ).2.2
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hh ht (abs_nonneg _)
    ((abs_nonneg _).trans hh)) zero_le_two).trans_eq (by ring)

theorem Site.mixed_error (h : Site v z₀ θ) (hγ : VerySoft γ) (hw : Weight f c C s A)
    (hd : Separated v z₀ K D₀) (hk : 0 ≤ K) (hg : ScoreSize f (L*√K)) (hl : 0 ≤ L)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |mixedError f γ v ξ η θ z₀| ≤ 9*(L*D₀)*K*totalGain f v z₀ θ := by
  have he := (unit_eval _ hη).trans (hd.value hg hk (span_left v z₀))
  have ha := (h.gainOne_bound hg hη).trans (hd.twice hk hl)
  have hh := radialOne_le hγ h.radius hξ
  obtain ⟨hx,hy,_⟩ := total_bounds hw v z₀ θ
  have hx' := cancel_speed h.radius ha hh
  have hy' := cancel_speed h.radius he hh
  rw [mixedError,mul_sub,mul_comm (radialOne _ _ _) (_ * _),mul_assoc,
    mul_comm (radialOne _ _ _) (_ * _),mul_assoc (f _)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (f _)]
  exact (add_le_add (mul_le_mul hx hx' (abs_nonneg _) (total_nonneg hw _ _ _))
    (mul_le_mul hy hy' (abs_nonneg _) (total_nonneg hw _ _ _))).trans_eq (by ring)

theorem Site.transport_error (h : Site v z₀ θ) (hd : Separated v z₀ K D₀)
    (hk : 0 ≤ K) (hg : ScoreSize f (L*√K)) (hl : 0 ≤ L)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |transportError f v z₀ θ ξ η| ≤ 2*(L*D₀)*K := by
  have he := (h.pair_difference hg).trans (hd.twice hk hl)
  have hh := acceleration_bound h.radius h.angle hξ hη
  refine (eval_bound _ _).trans ((mul_le_mul he hh (norm_nonneg _)
    ((norm_nonneg _).trans he)).trans_eq ?_)
  have hr := h.radius
  field_simp

theorem Site.kernel_error (h : Site v z₀ θ) (hγ : VerySoft γ)
    (hd : Separated v z₀ K D₀) (hk : 0 ≤ K) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |radialTwo γ z₀ ξ η| ≤ 18 * D₀^2 * K := by
  have hr := h.radius
  refine (radialTwo_le hγ _ hξ hη).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < z₀.1^2)]
  linarith only [hd.inverse hk]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
