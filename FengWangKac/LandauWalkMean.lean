import FengWangKac.LandauWalkLaw

/-! # Smoothness from all words and the averaged spatial derivatives -/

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
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}

theorem smooth_of_words (hd : ∀ I : Word, Differentiable ℝ (partialD I f)) :
    ContDiff ℝ ∞ f := by
  suffices ∀ n : ℕ, ∀ I : Word, ContDiff ℝ n (partialD I f) from
    contDiff_infty.mpr fun n => this n []
  intro n
  induction n with
  | zero =>
    intro I
    simpa using (hd I).continuous
  | succ n ih =>
    intro I
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨hd I,by simp,contDiff_clm_apply_iff.mpr ?_⟩
    intro w
    have he : (fun x => fderiv ℝ (partialD I f) x w) =
        fun x => ∑ i, w i * partialD (i::I) f x :=
      funext fun x => Sharp.Common.expansion _ _
    rw [he]
    exact ContDiff.sum fun i _ => contDiff_const.mul (ih (i::I))

theorem Family.word_mean (h : Family g₀) (ρ : Law R) (I : Word) :
    partialD I (mean ρ g₀) = mean ρ (fun w => partialD I (g₀ w)) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [cons,ih]
    funext x
    obtain ⟨hi,hd⟩ := (h.tail I).mean_derivative ρ x
    rw [D,hd.fderiv,ContinuousLinearMap.integral_apply hi]
    rfl

theorem Family.mean_smooth (h : Family g₀) (ρ : Law R) : ContDiff ℝ ∞ (mean ρ g₀) := by
  apply smooth_of_words
  intro I
  rw [h.word_mean]
  exact fun x => ((h.tail I).mean_derivative ρ x).2.differentiableAt

end Walk

end Landau

end FengWangKac
