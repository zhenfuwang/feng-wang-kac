import FengWangKac.BoltzmannHessianExchange

/-! # Exact splitting of the stationary balance and coercivity at the square power -/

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

theorem pair_split (hf : Weight f c C a A)
    (hm : ∀ v, Maximizer p' (curvature f v) (e₀' v) (k₀ v)) (P Q : Pair) :
    centerChange p' e₀' k₀ f P Q =
      remainder p' e₀' k₀ f P.1 P.2 Q.1 + remainder p' e₀' k₀ f P.2 P.1 Q.2 -
      (defect p' e₀' k₀ f P.1 Q.1 + defect p' e₀' k₀ f P.2 Q.2) := by
  have h₁ := change hf hm P.1 P.2 Q.1
  have h₂ := change hf hm P.2 P.1 Q.2
  change centerAt _ _ _ _ _ P.swap - centerAt _ _ _ _ _ P.swap = _ at h₂
  rw [centerAt_swap,centerAt_swap] at h₂
  simp only [Prod.mk.eta] at h₁
  unfold centerChange
  linarith only [h₁,h₂]

theorem square_cost (ha : 0 ≤ a) (X : ℝ) :
    (max X 0)^(2:ℝ) - term 2 a X ≥ (a-max X 0)^2 := by
  rw [term,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.rpow_two,Real.rpow_two]
  rcases le_total 0 X with h|h
  · rw [max_eq_left h]
    exact le_of_eq (by ring)
  rw [max_eq_right h]
  nlinarith

theorem square_lower (hm : ∀ v, Maximizer 2 (curvature f v) (e₀' v) (k₀ v))
    (v z : Velocity) :
    (∑ i, (k₀ z i - clip (curvature f v) (e₀' z) i)^2) +
      form 2 (e₀' z) (k₀ z) (scoreAt f z - scoreAt f v) (scoreAt f z - scoreAt f v) ≤
        defect 2 e₀' k₀ f v z := by
  refine add_le_add (le_trans ?_ (sub_le_sub (score_le_phi (by norm_num : (0:ℝ) ≤ 2)
    (curvature f v) (hm z).ortho) le_rfl)) le_rfl
  rw [score,value,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => square_cost ((hm z).nonneg i) _

end Fisher.Hessian
end FengWangKac.Boltzmann
