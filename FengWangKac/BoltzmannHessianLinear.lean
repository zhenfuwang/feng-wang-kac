import FengWangKac.BoltzmannHessianSupport
import FengWangKac.BoltzmannHSEhVelocity

/-! # Differentiating the fixed supporting test along a smooth cutoff orbit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation
open Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {p' q' : ℝ} {ξ ξ' ξ₀ ξ₁ ζ₀ η₀ η₁ : Velocity} {i j₀ : Fin 3}
variable {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate} {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {E : Axes} {h₀ : coeff} {G₀ : Hess} {ℓ₀ : Covector}

theorem derivative (hu : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T)
    (p : ℝ) (E : Axes) (h₀ : coeff) (ℓ₀ : Covector) (v : Velocity) :
    HasDerivWithinAt (fun r => linear p E h₀ ℓ₀ v (u r))
      (linear p E h₀ ℓ₀ v (Q (full b γ) (u t) (u t))) (Icc 0 T) t := by
  have h := hu.equation
  have h₁ := h.value ht v
  refine HasDerivWithinAt.fun_sum ?_
  intro i _
  have h₂ := h.first_direction ht v (E i)
  have h₃ := h.second_direction ht (fun _ hr => hu.smooth hr) (hu.smooth_velocity ht) v (E i) (E i)
  exact (((((h₂.const_mul (2*ℓ₀ (E i))).sub
    (h₁.const_mul (ℓ₀ (E i)^2))).sub h₃).const_mul
      (p * h₀ i ^ (p-1))).sub (h₁.const_mul ((p-1)*h₀ i^p)))

theorem simple_price (hp : 1 < p') (hp' : p' ≤ 2) (hK : 1 ≤ K)
    (ha : a ∈ Icc 0 K) (hX : |X| ≤ K) (hM : 0 ≤ M) (hY : |Y| ≤ M)
    (hZ : |z₀| ≤ M) (hW : |x₀| ≤ M) :
    |p'*a^(p'-1)*(2*X*Y-X^2*z₀-x₀) - (p'-1)*a^p'*z₀| ≤ 9*K^3*M := by
  have hk := zero_lt_one.trans_le hK
  have hp₀ := zero_lt_one.trans hp
  have hp₁ := sub_pos.mpr hp
  have ha₀ := ha.1
  have h₁ : a^(p'-1) ≤ K := (Real.rpow_le_rpow ha.1 ha.2 hp₁.le).trans
    (Real.rpow_le_self_of_one_le hK (by linarith))
  have h₂ : a^p' ≤ K^2 := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow ha.1 ha.2 hp₀.le).trans (Real.rpow_le_rpow_of_exponent_le hK hp')
  have hpow := pow_le_pow_right₀ hK (by decide : 2 ≤ 3)
  have hi : K ≤ K^2 := by nlinarith
  have hu : |2*X*Y-X^2*z₀-x₀| ≤ 4*K^2*M := by
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hW).trans ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_pow]
    have he := mul_le_mul (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ)≤2))
      hY (abs_nonneg _) (by positivity)
    have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hX 2) hZ (abs_nonneg _) (by positivity)
    linarith only [he,hh,mul_le_mul_of_nonneg_right hi hM,mul_le_mul_of_nonneg_right hK hM]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ p'*a^(p'-1)),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (p'-1)*a^p')]
  have he := mul_le_mul (mul_le_mul hp' h₁ (by positivity) (by norm_num)) hu
    (abs_nonneg _) (by positivity)
  have hh := mul_le_mul (mul_le_mul (by linarith : p'-1 ≤ 1) h₂ (by positivity) zero_le_one)
    hZ (abs_nonneg _) (by positivity)
  linarith only [he,hh,mul_le_mul_of_nonneg_right hpow hM]

end Fisher.Hessian
end FengWangKac.Boltzmann
