import FengWangKac.BoltzmannCoerciveConvergence
import FengWangKac.BoltzmannRelaxationPolynomial

/-! # Integrability of quadratic tests against arbitrary Gaussian bounded densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem test_int (hf : TwoGaussians f c C a A) (hm : Measurable f) (hh : QuadraticTest h K) :
    Integrable (fun v => h v * f v) := by
  refine ((energy_bell hf.decay C).const_mul K).mono'
    (hh.measurable.mul hm).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  exact hh.majorant ((Real.norm_of_nonneg (hf.pos _).le).trans_le (hf.upper _))

theorem test_square (hC : 0 < C) (ha : 0 < a) (hh : QuadraticTest h K) :
    Integrable (fun v => bell C a v * (h v)^2) := by
  have hm : Measurable (bell C a) := by unfold bell; fun_prop
  refine ((gaussian_power 2 ha).const_mul (C*K^2)).mono'
    (hm.mul (hh.measurable.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hp : 0 < bell C a v := mul_pos hC (exp_pos _)
  have he := pow_le_pow_left₀ (norm_nonneg _) (hh.bound v) 2
  rw [Real.norm_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
  rw [Real.norm_eq_abs,sq_abs] at he
  refine (mul_le_mul_of_nonneg_left he hp.le).trans_eq ?_
  unfold bell
  ring

theorem polynomial_integral (hf : TwoGaussians f c C a A) (hp : PositiveDensity f)
    (hm : Measurable f) (x : ℝ) (z : Velocity) (y : ℝ) :
    (∫ v, Relaxation.polynomial x z y v * f v) =
      x + (∫ v, ⟪v,z⟫_ℝ*f v) + y * (∫ v, ‖v‖^2*f v) := by
  have h₀ := hp.integrable.const_mul x
  have h₁ := test_int hf hm (momentum_test z)
  have h₂ := (test_int hf hm energy_test).const_mul y
  simp only [Relaxation.polynomial,add_mul,mul_assoc y]
  rw [integral_add (h₀.add'' h₁) h₂,integral_add h₀ h₁,integral_const_mul,integral_const_mul,
    hp.mass,mul_one]

end HardRelaxation

end FengWangKac.Boltzmann
