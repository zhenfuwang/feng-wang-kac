import FengWangKac.LandauWalkProducts
import FengWangKac.LandauWalkSupport

/-! # Tame growth of the local Coulomb reaction in a cutoff region -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}

theorem Supported.react (he : Supported f R) (ψ : Velocity → ℝ) :
    Supported (reaction ψ f) R := by
  intro x hx
  simp [reaction,he _ hx]

theorem reaction_bound (hq : ContDiff ℝ ∞ ψ) (he : Supported ψ R) (n : ℕ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Velocity → ℝ) (M : ℝ), ContDiff ℝ ∞ f →
      (∀ y, ‖bundle n f y‖ ≤ M) → (∀ y, |f y| ≤ K) →
      (∀ I : Word, I.length < n → ∀ y, |partialD I f y| ≤ K) →
      ∀ x, ‖bundle n (reaction ψ f) x‖ ≤ C*M := by
  obtain ⟨B,hB,hb⟩ := he.bound hq n
  let C : ℝ := 2^n * (B * (2^n * K))
  refine ⟨1 + √(Fintype.card (Index n) * C^2),by positivity,?_⟩
  intro f M hf hm hl hk x
  have hM := (norm_nonneg _).trans (hm x)
  have h (I : Word) (hi : I.length ≤ n) : |partialD I (reaction ψ f) x| ≤ C*M := by
    have hcc : C*M = 2^n * (B * (2^n * (K*M))) := by unfold C; ring
    rw [hcc]
    refine product_bound hq (hf.mul hf) hi (by positivity) ?_
    intro J L h
    exact mul_le_mul ((component (by omega : J.length ≤ n) _ _).trans (hb x))
      (square_bound hf (by omega : L.length ≤ n) (hm x) (fun I hi => hk I hi x) (hl x))
      (abs_nonneg _) hB.le
  refine (bundle_bound h).trans ?_
  rw [mul_pow,← mul_assoc,Real.sqrt_mul' _ (sq_nonneg M),Real.sqrt_sq hM]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM

end Walk

end Landau

end FengWangKac
