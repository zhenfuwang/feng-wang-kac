import FengWangKac.LandauCutJetSum

/-! # Absorbing the commutator with half the dissipative term -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem word_card (n : ℕ) : (Fintype.card (Fin n → Fin 3) : ℝ) = 3^n := by
  simp

theorem defect_bound (hα : 0 ≤ α)
    (hh : ∀ I : Word, I.length = n →
      |partialD I g x - α^2 * frameLaplacian S (partialD I f) x| ≤
        C * jetSize n m₀ α S f x) :
    defect n S α f g x ≤ 2*(3^n*C)*√(orderedSquare n f x)*jetSize n m₀ α S f x := by
  have hz := jetSize_pos n m₀ hα S f x
  refine (le_abs_self _).trans ?_
  rw [show 2*(3^n*C)*√(orderedSquare n f x)*jetSize n m₀ α S f x =
    (Fintype.card (Fin n → Fin 3) : ℝ) *
      ((2*√(orderedSquare n f x)) * (C*jetSize n m₀ α S f x)) by rw [word_card]; ring]
  refine uniform_sum fun I => ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ordered_le I f x) (by norm_num))
    (hh (List.ofFn I) (by simp)) (abs_nonneg _) (by positivity)

theorem jet_young (hC : 0 ≤ C) (hY : 0 ≤ Y) (hX : 0 ≤ X) (m : ℝ) (α : ℝ) :
    2*C*√Y*(m + √Y + α*√X) ≤ (C^2+3*C)*(Y+m^2) + α^2*X := by
  have h₁ := mul_nonneg hC (sq_nonneg (m - √Y))
  have h₂ := sq_nonneg (C * √Y - α * √X)
  have h₃ := mul_nonneg (show 0 ≤ C^2+2*C by positivity) (sq_nonneg m)
  have e : √Y ^ 2 = Y := Real.sq_sqrt hY
  have e' : √X ^ 2 = X := Real.sq_sqrt hX
  have he : 2*C*√Y*(m + √Y + α*√X) + (C*(m - √Y)^2 + (C * √Y - α * √X)^2 +
      (C^2+2*C)*m^2) = (C^2+3*C)*(Y+m^2) + α^2*X := by
    ring_nf
    simp only [e,e']
    ring
  exact (le_add_of_nonneg_right (add_nonneg (add_nonneg h₁ h₂) h₃)).trans_eq he

end Cut

end Landau

end FengWangKac
