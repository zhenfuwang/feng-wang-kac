import FengWangKac.BoltzmannAppendixPrincipalBudget

/-! # Separate first-order and second-order control on velocity segments -/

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

def jetScale (c C s A : ℝ) := 2 * (1 + heightCost c C s A)

structure ScoreSize (f : Velocity → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  diff : Differentiable ℝ (logDensity f)
  score : slope f = fderiv ℝ (logDensity f)
  first : ∀ v, ‖slope f v‖ ≤ L * bracket v

theorem scale_one (hw : Weight f c C s A) : 1 ≤ jetScale c C s A := by
  unfold jetScale
  linarith only [hw.cost]

theorem score_size (hw : Weight f c C s A) (h : SlopeCap f C s K) (hk : 0 ≤ K) :
    ScoreSize f (jetScale c C s A * √K) := by
  have hc := hw.cost
  have hp := zero_le_one.trans (scale_one hw)
  refine ⟨by positivity,hw.log.differentiable (by norm_num),hw.score,fun v => ?_⟩
  have hv := bracket_pos v
  refine le_of_sq_le_sq ((h v).trans ?_) (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hk,mul_comm (jetScale c C s A ^ 2),mul_assoc]
  have he : heightCost c C s A ≤ jetScale c C s A ^ 2 := by
    exact (show heightCost c C s A ≤ jetScale c C s A by
      unfold jetScale; linarith only [hc]).trans (le_self_pow₀ (scale_one hw) (by decide))
  exact mul_le_mul_of_nonneg_left
    ((hw.upper v).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))) hk

theorem jet_control (hw : Weight f c C s A) (hg : SlopeCap f C s K)
    (hh : BendCap f C s K) (hk : 1 ≤ K) : LogControl f (jetScale c C s A * K) := by
  have hp := zero_le_one.trans (scale_one hw)
  have hk' := zero_le_one.trans hk
  have hs := score_size hw hg hk'
  refine LogControl.of_second (by positivity) hw.log ?_ ?_
  · intro v
    rw [← hw.score]
    exact (hs.first v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hk',le_self_pow₀ hk (by decide)⟩) hp) (bracket_pos v).le)
  intro v
  have he := mul_le_mul_of_nonneg_left (hw.upper v) hk'
  unfold jetScale
  linarith only [hw.score_bound v,hg v,hh v,he,mul_nonneg hk' (sq_nonneg (bracket v))]

theorem energy_mem (hv : bracket v ≤ R) : v ∈ energyBall (R^2) := by
  have he := pow_le_pow_left₀ (bracket_pos v).le hv 2
  rw [bracket_sq] at he
  exact he

theorem ScoreSize.increment (hg : ScoreSize f L) (hv : bracket v ≤ R)
    (hw : bracket w ≤ R) : |log (f v) - log (f w)| ≤ L*R*‖v-w‖ := by
  have hr := (bracket_ge_one v).trans hv
  rw [← Real.norm_eq_abs]
  refine (energyBall_convex (one_le_pow₀ hr (n := 2))).norm_image_sub_le_of_norm_fderiv_le
    (f := logDensity f) (fun y _ => hg.diff y) (fun y hy => ?_) (energy_mem hw) (energy_mem hv)
  rw [← hg.score]
  refine (hg.first y).trans (mul_le_mul_of_nonneg_left ?_ hg.nonneg)
  exact le_of_sq_le_sq (by rw [bracket_sq]; exact hy) (zero_le_one.trans hr)

theorem score_variation (hw : Weight f c C s A) (hg : LogControl f L)
    (hv : bracket v ≤ R) (hy : bracket w ≤ R) :
    ‖slope f v - slope f w‖ ≤ L * R^2 * ‖v-w‖ := by
  rw [hw.score]
  exact hg.variation _ (one_le_pow₀ ((bracket_ge_one v).trans hv)) v (energy_mem hv) w (energy_mem hy)

theorem score_remainder (hw : Weight f c C s A) (hg : LogControl f L)
    (hv : bracket v ≤ R) (hy : bracket w ≤ R) :
    |log (f v) - log (f w) - slope f w (v-w)| ≤ L * R^2 * ‖v-w‖^2 := by
  rw [hw.score]
  exact hg.remainder (one_le_pow₀ ((bracket_ge_one v).trans hv)) (energy_mem hv) (energy_mem hy)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
