import FengWangKac.BoltzmannAppendixGaussianLower

/-! # Gaussian derivative bounds with explicit dependence on the small exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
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

def gauss (s : ℝ) (v : Velocity) := exp (-s*‖v‖^2)

theorem gauss_pos (s : ℝ) (v : Velocity) : 0 < gauss s v := exp_pos _

theorem gauss_one (hs : 0 ≤ s) (v : Velocity) : gauss s v ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _))

theorem gauss_smooth (s : ℝ) : ContDiff ℝ 2 (gauss s) :=
  (contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp

theorem gauss_energy (s : ℝ) (v : Velocity) : s*‖v‖^2 * gauss s v ≤ 1 := by
  rw [gauss,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  linarith only [add_one_le_exp (s*‖v‖^2)]

def gaussLinear (s : ℝ) : Velocity →L[ℝ] Velocity →L[ℝ] ℝ := -(2*s) • innerSL ℝ

theorem gauss_linear_norm (hs : 0 ≤ s) (v : Velocity) :
    ‖gaussLinear s v‖ = 2*s*‖v‖ := by
  rw [gaussLinear,ContinuousLinearMap.smul_apply,norm_smul,norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*s),innerSL_apply_norm]

theorem gauss_derivative (s : ℝ) :
    fderiv ℝ (gauss s) = fun v => gauss s v • gaussLinear s v := by
  funext v
  refine ((Packets.norm_squared_deriv v).const_mul (-s)).exp.fderiv.trans ?_
  rw [gaussLinear,ContinuousLinearMap.smul_apply]
  congr 1
  ext z
  simp
  ring

theorem gauss_gradient_norm (hs : 0 ≤ s) (v : Velocity) :
    ‖fderiv ℝ (gauss s) v‖ = gauss s v * (2*s*‖v‖) := by
  rw [gauss_derivative,norm_smul,gauss_linear_norm hs,Real.norm_of_nonneg (gauss_pos s v).le]

theorem gauss_first (hs : 0 ≤ s) (v : Velocity) :
    ‖fderiv ℝ (gauss s) v‖ ≤ 2*√s := by
  rw [gauss_gradient_norm hs]
  have hh := gauss_pos s v
  have hm := mul_le_mul (gauss_energy s v) (gauss_one hs v) hh.le zero_le_one
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (2:ℝ) (√s),Real.sq_sqrt hs]
  linarith only [mul_le_mul_of_nonneg_left hm hs]

theorem gauss_second (hs : 0 ≤ s) (v : Velocity) :
    ‖fderiv ℝ (fderiv ℝ (gauss s)) v‖ ≤ 6*s := by
  have he : ‖gaussLinear s‖ ≤ 2*s :=
    (gaussLinear s).opNorm_le_bound (by positivity) (fun z => (gauss_linear_norm hs z).le)
  have hd := (gauss_smooth s).differentiable (by norm_num) v
  rw [gauss_derivative]
  refine (Packets.derivative_smul hd (gaussLinear s).differentiableAt).trans ?_
  rw [ContinuousLinearMap.fderiv,abs_of_pos (gauss_pos _ _),gauss_gradient_norm hs,
    gauss_linear_norm hs]
  have ht := mul_le_mul (gauss_one hs v) he (norm_nonneg (gaussLinear s)) zero_le_one
  linarith only [ht,mul_le_mul_of_nonneg_left (gauss_energy s v) hs]

end Regularized
end Appendix

end FengWangKac.Boltzmann
