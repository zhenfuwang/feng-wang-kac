import FengWangKac.LandauCutRemainder
import FengWangKac.LandauWalkProducts

/-! # Lower jets and the reaction term in a polynomial spatial weight -/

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

def Prior (n m : ℕ) (M : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  ∀ I : Word, I.length < n → |partialD I f x| ≤ M*weight m x

def jetSize (n m : ℕ) (α : ℝ) (S : DiffusionFrame) (f : Velocity → ℝ) (x : Velocity) :=
  weight m x + √(orderedSquare n f x) + α*√(energy n S f x)

theorem jetSize_pos (n m : ℕ) (hα : 0 ≤ α) (S : DiffusionFrame) (f : Velocity → ℝ)
    (x : Velocity) : 0 < jetSize n m α S f x := by
  have := weight_pos m x
  unfold jetSize
  positivity

theorem Prior.word (hp : Prior n m₀ M f x) (hm : 0 < M) (hα : 0 ≤ α) (S : DiffusionFrame)
    (hi : I.length ≤ n) : |partialD I f x| ≤ (M+1)*jetSize n m₀ α S f x := by
  have hw := weight_pos m₀ x
  have ht := Real.sqrt_nonneg (orderedSquare n f x)
  have hs := mul_nonneg hα (Real.sqrt_nonneg (energy n S f x))
  have hz := jetSize_pos n m₀ hα S f x
  rcases hi.eq_or_lt with hi|hi
  · refine (word_le hi f x).trans ?_
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_of_le (mul_nonneg hm.le hz.le) (by unfold jetSize; linarith)
  · refine (hp I hi).trans (mul_le_mul (by linarith) ?_ hw.le (by positivity))
    unfold jetSize
    linarith

theorem Prior.reaction (hp : Prior n m₀ M f x) (hm : 0 < M) (hα : 0 ≤ α) (hc : 0 < C)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ ψ)
    (hb : ∀ J : Word, J.length ≤ n → |partialD J ψ x| ≤ C)
    (S : DiffusionFrame) (hi : I.length = n) (hn : 0 < n) :
    |partialD I (Walk.reaction ψ f) x| ≤
      (2^n*C*(2^n*M*(M+1))) * jetSize n m₀ α S f x := by
  have hz := jetSize_pos n m₀ hα S f x
  have hw (J : Word) (hj : J.length < n) : |partialD J f x| ≤ M :=
    (hp J hj).trans (mul_le_of_le_one_right hm.le (weight_one _ _))
  rw [show (2^n*C*(2^n*M*(M+1))) * jetSize n m₀ α S f x =
      2^n*(C*(2^n*(M*((M+1)*jetSize n m₀ α S f x)))) by ring]
  refine product_bound hg (hf.mul hf) hi.le (by positivity) fun J K hj =>
    mul_le_mul (hb J (by omega)) ?_ (abs_nonneg _) hc.le
  refine product_bound hf hf (show K.length ≤ n by omega) (by positivity) fun U V hu => ?_
  by_cases h : U.length < n
  · exact mul_le_mul (hw U h) (hp.word hm hα S (by omega)) (abs_nonneg _) hm.le
  · rw [mul_comm]
    exact mul_le_mul (hw V (by omega)) (hp.word hm hα S (by omega)) (abs_nonneg _) hm.le

end Cut

end Landau

end FengWangKac
