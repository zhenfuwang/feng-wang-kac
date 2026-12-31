import FengWangKac.BoltzmannHessianBasis
import FengWangKac.BoltzmannHessianDecomposition

/-! # Coercivity at collisions for every admissible supporting frame -/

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


def loss (p : ℝ) (e : Velocity → Axes) (k : Velocity → coeff)
    (f : Velocity → ℝ) (v z : Velocity) :=
  (p-1) * distance p (e v) (k v) (e z) (k z) +
    form p (e z) (k z) (scoreAt f z - scoreAt f v) (scoreAt f z - scoreAt f v)

theorem loss_nonneg (hp : 1 < p')
    (hm : ∀ v, Maximizer p' (curvature f v) (e₀' v) (k₀ v)) (v z : Velocity) :
    0 ≤ loss p' e₀' k₀ f v z :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hp.le) (distance_nonneg _ _ _ _ _))
    (form_nonneg (one_pos.trans hp).le (hm z).nonneg _)

theorem loss_le (hp : 1 < p') (hp' : p' ≤ 2)
    (hm : ∀ v, Maximizer p' (curvature f v) (e₀' v) (k₀ v)) (v z : Velocity) :
    loss p' e₀' k₀ f v z ≤ defect p' e₀' k₀ f v z :=
  add_le_add ((hm v).distance_bound (hm z).ortho (hm z).nonneg hp hp') le_rfl

theorem change_upper (hf : Weight f c C a A) (hp : 1 < p') (hp' : p' ≤ 2)
    (hm : ∀ v, Maximizer p' (curvature f v) (e₀' v) (k₀ v)) (P Q : Pair) :
    centerChange p' e₀' k₀ f P Q ≤
      remainder p' e₀' k₀ f P.1 P.2 Q.1 + remainder p' e₀' k₀ f P.2 P.1 Q.2 -
      (loss p' e₀' k₀ f P.1 Q.1 + loss p' e₀' k₀ f P.2 Q.2) := by
  rw [pair_split hf hm]
  exact sub_le_sub le_rfl (add_le_add (loss_le hp hp' hm _ _) (loss_le hp hp' hm _ _))

end Fisher.Hessian
end FengWangKac.Boltzmann
