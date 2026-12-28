import FengWangKac.LandauWalkTime

/-! # From coordinate jets to arbitrary directions and spatial moduli -/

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
variable {𝓜 : Model R}

theorem commute (hf : ContDiff ℝ ∞ f) (I : Word) (v : Velocity) :
    partialD I (D v f) = D v (partialD I f) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [cons,ih]
    exact funext fun x => D_comm ((smooth hf I).contDiffAt (x := x)) _ _

def Bounds (n : ℕ) (f : Velocity → ℝ) (K : ℝ) : Prop :=
  ∀ I : Word, I.length ≤ n → ∀ y, |partialD I f y| ≤ K

theorem Bounds.size (h : Bounds n f K) : 0 ≤ K := (abs_nonneg _).trans (h [] (by simp) 0)

theorem Bounds.mono (h : Bounds n f K) (hm : N ≤ n) : Bounds N f K :=
  fun I hi => h I (hi.trans hm)

theorem Bounds.gradient (h : Bounds (n+1) f K) (hi : I.length ≤ n) (y : Velocity) :
    ‖fderiv ℝ (partialD I f) y‖ ≤ 3*K :=
  Sharp.Common.operator_bound h.size fun j => h (j::I) (Nat.succ_le_succ hi) y

theorem Bounds.direction (h : Bounds (n+1) f K) (hf : ContDiff ℝ ∞ f) (v : Velocity) :
    Bounds n (D v f) (3*K*‖v‖) := by
  intro I hi y
  rw [commute hf,D,← Real.norm_eq_abs]
  exact ((fderiv ℝ (partialD I f) y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h.gradient hi y) (norm_nonneg _))

theorem Bounds.lip (h : Bounds (n+1) f K) (hf : ContDiff ℝ ∞ f)
    (hi : I.length ≤ n) (x y : Velocity) :
    |partialD I f x - partialD I f y| ≤ 3*K*‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (smooth hf I).differentiable (by simp) z) (fun z _ => h.gradient hi z)
    (mem_univ y) (mem_univ x)

theorem uniform_bounds (𝓜 : Model R) (h : Start R B T f) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Mesh 𝓜 B T f) (j : ℕ), j ≤ p.length → Bounds n (p.u j) K := by
  obtain ⟨K,hK,hk⟩ := uniform 𝓜 h n
  exact ⟨K,hK,fun p j hj I hi y => (component hi _ _).trans (hk p j hj y)⟩

end Walk

end Landau

end FengWangKac
