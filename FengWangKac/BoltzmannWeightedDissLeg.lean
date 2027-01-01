import FengWangKac.BoltzmannWeightedDissChannels

/-! # Recovery of a single-particle score increment at grazing angles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted

theorem restore (e z a d : Velocity) (he : ‖e‖ = 1) :
    2*‖a‖^2 ≤ ‖cross e ((2:ℝ) • a) + cross z d‖^2 +
      (⟪e,(2:ℝ) • a⟫_ℝ + ⟪z,d⟫_ℝ)^2 + ‖z‖^2*‖d‖^2 := by
  have hv := sq_nonneg ‖cross e a + cross z d‖
  have hw := sq_nonneg (⟪e,a⟫_ℝ + ⟪z,d⟫_ℝ)
  rw [map_smul,norm_add_sq_real,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
  rw [norm_add_sq_real] at hv
  simp only [cross_norm_sq,he] at hv ⊢
  linarith only [hv,hw]

def increment (f : Velocity → ℝ) (p q : Pair) := logGradient f p.1 - logGradient f q.1

theorem recover (f : Velocity → ℝ) (p q : Pair) :
    2*‖increment f p q‖^2 ≤
      ‖cross (incoming q) (parallel f p - parallel f q) + (rotation f p - rotation f q)‖^2 +
      (⟪(incoming q:Velocity),parallel f p - parallel f q⟫_ℝ + (component f p - component f q))^2 +
      chord p q ^ 2 * ‖difference f p‖^2 := by
  have he : (2:ℝ) • increment f p q =
      parallel f p - parallel f q + (difference f p - difference f q) := by
    unfold increment parallel difference
    module
  have h := restore (incoming q) ((incoming p:Velocity) - (incoming q:Velocity))
    (increment f p q) (difference f p) (unit_norm _)
  rw [he,
    map_add,map_sub _ (difference f p),map_sub cross,LinearMap.sub_apply,
    inner_add_right,inner_sub_right _ (difference f p),inner_sub_left] at h
  unfold rotation component chord
  rw [show ∀ x y z w : Velocity, x + (y-z) + (w-y) = x + (w-z) by intros; abel,
    show ∀ x y z w : ℝ, x + (y-z) + (w-y) = x + (w-z) by intros; ring] at h
  exact h

theorem chord_payment (f : Velocity → ℝ) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) :
    surplus j₀ q₀/8 * (chord p q₀ ^ 2 * ‖difference f p‖^2) ≤ payment j₀ f p q₀ := by
  have h₁ := (surplus_bounds j₀ q₀).2
  rw [show margin j₀ q₀ = margin j₀ p by simp only [margin,allowance,pairSize,he,hr]] at h₁
  have hd : 0 ≤ chord p q₀ := norm_nonneg _
  have h₂ := mul_le_mul_of_nonneg_right (chord_le p q₀) hd
  have h₃ := (pow_le_pow_left₀ (norm_nonneg _) (show ‖difference f p‖ ≤ size f p from
    norm_sub_le _ _) 2).trans (size_sq f p)
  have h₄ := mul_le_mul h₁ (mul_le_mul (show chord p q₀ ^ 2 ≤ 2 * chord p q₀ by rwa [sq]) h₃
    (sq_nonneg _) (by positivity)) (by positivity) (mul_nonneg zero_le_two (margin_nonneg _ _))
  unfold payment
  linarith only [h₄]

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
