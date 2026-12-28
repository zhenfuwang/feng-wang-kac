import FengWangKac.LandauCutGrowthWindow
import FengWangKac.LandauCutEllipticity

/-! # Polynomial weights for the norm and its ordered components -/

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

theorem square_weight (n : ℕ) (x : Velocity) : weight (n+n) x = weight n x ^ 2 := by
  rw [weight_add,sq]

theorem square_bound (h : ∀ I : Word, I.length = n → |partialD I f x| ≤ A*weight m₀ x) :
    orderedSquare n f x ≤ 3^n*A^2 * weight (m₀+m₀) x := by
  calc
    _ ≤ ∑ _ : Fin n → Fin 3, (A*weight m₀ x)^2 := by
      refine Finset.sum_le_sum fun I _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h (List.ofFn I) (by simp)) _
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,word_card,square_weight]
      ring

theorem of_square_bound (h : orderedSquare n f x ≤ A * weight (m₀+m₀) x) (hi : I.length = n) :
    |partialD I f x| ≤ √A * weight m₀ x := by
  refine (word_le hi f x).trans ((sqrt_le_sqrt h).trans_eq ?_)
  rw [square_weight,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (weight_pos _ _).le]

theorem square_support (hs : Supported f R) (n : ℕ) : Supported (orderedSquare n f) R := by
  intro x hx
  unfold orderedSquare orderedD
  exact Finset.sum_eq_zero fun I _ => by rw [hs.word _ _ hx]; norm_num

theorem Dissipates.growth (hd : Dissipates n m₀ K α S f g x) (hs : frameTrace S ≤ L)
    (ha : α ∈ Icc (0:ℝ) 1) :
    Growth (m₀+m₀) K L (orderedSquare n f) x (squareRate n f g x) := by
  refine ⟨S,α^2,hs,⟨sq_nonneg _,pow_le_one₀ ha.1 ha.2⟩,?_⟩
  rw [square_weight]
  exact le_trans hd (sub_le_self _ (mul_nonneg (sq_nonneg _) (energy_nonneg _ _ _ _)))

end Cut

end Landau

end FengWangKac
