import FengWangKac.BoltzmannHSEhSupport
import FengWangKac.BoltzmannHessianApproximation

/-! # Supporting the curvature integral by a linear functional of the density and its derivatives -/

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

def curvature (f : Velocity → ℝ) (v : Velocity) : Hess :=
  -(fderiv ℝ (fderiv ℝ (logDensity f)) v)

def charge (p : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  f v * phi p (curvature f v)

def total (p : ℝ) (f : Velocity → ℝ) := ∫ v, charge p f v

/-- Linearization with a fixed covector, frame and nonnegative coefficients.
The same expression is used for densities and signed test functions. -/
def linear (p : ℝ) (E : Axes) (h₀ : coeff) (ℓ₀ : Covector) (v : Velocity)
    (g : Velocity → ℝ) :=
  ∑ i, (p * h₀ i ^ (p-1) * (2*ℓ₀ (E i) * fderiv ℝ g v (E i) -
      ℓ₀ (E i)^2 * g v - fderiv ℝ (fderiv ℝ g) v (E i) (E i)) -
    (p-1) * h₀ i ^ p * g v)

theorem evaluate (hf : Weight f c C s A) (v ξ : Velocity) :
    f v * curvature f v ξ ξ = (Appendix.Regularized.slope f v ξ)^2 * f v -
      fderiv ℝ (fderiv ℝ f) v ξ ξ := by
  have hv := hf.pos v
  rw [curvature,← hf.score,hf.slope_deriv]
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.sub_apply,bend,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem support_identity (hf : Weight f c C s A) (v : Velocity) (p : ℝ)
    (E : Axes) (h₀ : coeff) (ℓ₀ : Covector) :
    f v * value p E h₀ (curvature f v) - linear p E h₀ ℓ₀ v f =
      ∑ i, p*h₀ i^(p-1)*f v*(ℓ₀ (E i) - Appendix.Regularized.slope f v (E i))^2 := by
  have hv := hf.pos v
  unfold value linear
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  have hi := evaluate hf v (E i)
  have he : fderiv ℝ f v (E i) = Appendix.Regularized.slope f v (E i) * f v := by
    rw [Appendix.Regularized.slope,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp
  rw [he]
  linarith only [congrArg (fun z => p*h₀ i^(p-1)*z) hi]

theorem linear_le (hp : 1 < p') (hf : Weight f c C s A) (hE : Orthonormal ℝ E)
    (hh : ∀ i, 0 ≤ h₀ i) (ℓ₀ : Covector) (v : Velocity) :
    linear p' E h₀ ℓ₀ v f ≤ charge p' f v := by
  have hv := hf.pos v
  have hp' := zero_lt_one.trans hp
  apply le_trans _ (mul_le_mul_of_nonneg_left (value_le_phi hp hE hh (curvature f v)) hv.le)
  rw [← sub_nonneg,support_identity hf]
  exact Finset.sum_nonneg fun i _ => by have := hh i; positivity

theorem linear_eq (hf : Weight f c C s A) (hm : Maximizer p' (curvature f v) E h₀) :
    linear p' E h₀ (Appendix.Regularized.slope f v) v f = charge p' f v := by
  have he := support_identity hf v p' E h₀ (Appendix.Regularized.slope f v)
  rw [hm.eq] at he
  exact (sub_eq_zero.mp (by simpa using he :
    f v * phi p' (curvature f v) - linear p' E h₀ (Appendix.Regularized.slope f v) v f = 0)).symm

end Fisher.Hessian
end FengWangKac.Boltzmann
