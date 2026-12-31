import FengWangKac.BoltzmannHessianBalance

/-! # Separating the curvature deficit and the partner terms in a collision -/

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
variable {flows : ℕ → ℝ → Velocity → ℝ} {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {E : Axes} {h₀ : coeff} {G₀ : Hess} {ℓ₀ : Covector}

variable {e₀' : Velocity → Axes} {k₀ : Velocity → coeff}
local notation "scoreAt" => Appendix.Regularized.slope

/-- Contraction against the positive derivative of the clipped power. -/
def form (p : ℝ) (E : Axes) (k : coeff) (a b : Covector) :=
  ∑ i, p*k i^(p-1)*(a (E i)*b (E i))

theorem form_nonneg (hp : 0 ≤ p') (hk : ∀ i, 0 ≤ h₀ i) (a : Covector) :
    0 ≤ form p' E h₀ a a :=
  Finset.sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg hp (Real.rpow_nonneg (hk i) _)) (mul_self_nonneg _)

def companion (p : ℝ) (E : Axes) (k : coeff) (f : Velocity → ℝ) (w : Velocity) :=
  slope p E k (curvature f w) - form p E k (scoreAt f w) (scoreAt f w)

theorem split (hf : Weight f c C a A) (p : ℝ) (E : Axes) (k : coeff)
    (v w z : Velocity) :
    centerEval p E k (scoreAt f z) f (v,w) =
      value p E k (curvature f v) + companion p E k f w -
      form p E k (scoreAt f z - scoreAt f v) (scoreAt f z - scoreAt f v) +
      2*form p E k (scoreAt f z - scoreAt f v) (scoreAt f w) := by
  rw [center_square hf]
  unfold companion value slope form
  simp only [pairSlope,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  ring

def defect (p : ℝ) (e : Velocity → Axes) (k : Velocity → coeff)
    (f : Velocity → ℝ) (v z : Velocity) :=
  phi p (curvature f v) - value p (e z) (k z) (curvature f v) +
    form p (e z) (k z) (scoreAt f z - scoreAt f v) (scoreAt f z - scoreAt f v)

def remainder (p : ℝ) (e : Velocity → Axes) (k : Velocity → coeff)
    (f : Velocity → ℝ) (v w z : Velocity) :=
  companion p (e z) (k z) f w - companion p (e v) (k v) f w +
    2*form p (e z) (k z) (scoreAt f z - scoreAt f v) (scoreAt f w)

theorem defect_nonneg (hp : 1 < p')
    (hm : ∀ v, Maximizer p' (curvature f v) (e₀' v) (k₀ v)) (v z : Velocity) :
    0 ≤ defect p' e₀' k₀ f v z :=
  add_nonneg (sub_nonneg.mpr (value_le_phi hp (hm z).ortho (hm z).nonneg _))
    (form_nonneg (zero_le_one.trans hp.le) (hm z).nonneg _)

theorem change (hf : Weight f c C a A)
    (hm : ∀ v, Maximizer p' (curvature f v) (e₀' v) (k₀ v)) (v w z : Velocity) :
    centerAt p' e₀' k₀ f z (v,w) - centerAt p' e₀' k₀ f v (v,w) =
      remainder p' e₀' k₀ f v w z - defect p' e₀' k₀ f v z := by
  rw [centerAt,centerAt,split hf,split hf,(hm v).eq,sub_self]
  have hz (g : Covector) : form p' (e₀' v) (k₀ v) 0 g = 0 := by simp [form]
  rw [hz,hz,remainder,defect]
  ring

end Fisher.Hessian
end FengWangKac.Boltzmann
