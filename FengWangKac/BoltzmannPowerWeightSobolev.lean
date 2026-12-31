import FengWangKac.BoltzmannPowerWeightPotential

/-! # Cubic integrability with every polynomial velocity weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)

def root (f : Velocity → ℝ) := weight j₀ * amplitude f

theorem root_c1 (hf : LogSlice f c C a A L) : ContDiff ℝ 1 (root j₀ f) :=
  (show ContDiff ℝ 1 (weight j₀) from
    (contDiff_const.add (contDiff_norm_sq ℝ)).pow (j₀+1)).mul (amplitude_c1 hf)

theorem twice (v : Velocity) : weight j₀ v ^ 2 = weight (2*j₀+1) v := by
  rw [weight,weight,← pow_mul,show (j₀+1)*2 = 2*j₀+1+1 by omega]

theorem root_square (hf : PositiveDensity f) (v : Velocity) :
    ‖root j₀ f v‖^2 = weight (2*j₀+1) v * f v := by
  rw [root,Pi.mul_apply,norm_mul,mul_pow,amplitude_sq hf,Real.norm_of_nonneg
    (weight_pos j₀ _).le,twice]

theorem root_sixth (hf : PositiveDensity f) (v : Velocity) :
    ‖root j₀ f v‖^6 = weight (2*j₀+1) v ^ 3 * f v ^ 3 := by
  rw [show 6 = 2*3 by decide,pow_mul,root_square j₀ hf,mul_pow]

theorem cube_int (hf : LogSlice f c C a A L) :
    Integrable (fun v => weight j₀ v^3 * f v^3) := by
  have hh := Spread.background hf
  refine ((moment_int hf.density hf.bounds (by omega : 0 < 2*(j₀+1)*3)).const_mul (C^2)).mono'
    (((weight_continuous j₀).pow 3).mul (hf.continuous.pow 3)).aestronglyMeasurable ?_
  filter_upwards with v
  have hp := hh.nonneg v
  have hw := weight_pos j₀ v
  rw [Real.norm_of_nonneg (by positivity),pow_succ (f v) 2,weight_bracket,← pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (hh.bound v) 2) hp)
    (pow_nonneg (bracket_pos v).le _)).trans_eq ?_
  ring

theorem root_bound (hf : LogSlice f c C a A L) (v : Velocity) :
    energyDensity (root j₀ f) v ≤
      2 * (weight (2*j₀+1) v * energyDensity (amplitude f) v) +
      (8 * degree j₀^2) * Relaxation.weight (2*(2*j₀+1+1)) f v := by
  have hm := (amplitude_c1 hf).differentiable le_rfl
  rw [energyDensity,root,fderiv_mul (weight_diff j₀ v) (hm v)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (weight_pos j₀ v).le]
  refine (pow_le_pow_left₀ (by have := weight_pos j₀ v; positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (weight_norm j₀ v) (norm_nonneg _))) 2).trans ?_
  have h (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith only [sq_nonneg (x-y)]
  refine (h _ _).trans_eq ?_
  rw [mul_pow,mul_pow,amplitude_sq hf.density,Relaxation.weight,← weight_bracket,← twice,energyDensity]
  ring

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
