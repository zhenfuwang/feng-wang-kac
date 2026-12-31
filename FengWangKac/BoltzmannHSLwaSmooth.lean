import FengWangKac.BoltzmannHSLwaLift

/-! # Finite-order derivatives of angular families -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {Φ : X × Velocity → Y} {Λ₁ : X × Velocity → X →L[ℝ] Y}

theorem restrict_smooth (m : ℕ) (hc : Continuous Φ) (hΦ : ContDiff ℝ m Φ) :
    ContDiff ℝ m (restrictSphere hc) := by
  induction m generalizing Y with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (restrictSphere hc).continuous
  | succ m ih =>
    rw [Nat.cast_succ] at hΦ ⊢
    let A := ContinuousLinearMap.inl ℝ X Velocity
    let Λ₁ : X × Velocity → X →L[ℝ] Y := fun p => (fderiv ℝ Φ p).comp A
    have hΛ : ContDiff ℝ m Λ₁ := (hΦ.fderiv_right le_rfl).clm_comp contDiff_const
    have hD : Differentiable ℝ Φ :=
      hΦ.differentiable (by exact le_add_of_nonneg_left (by simp))
    have hd (x : X) (d : Direction) : HasFDerivAt (fun y => Φ (y,d)) (Λ₁ (x,d)) x :=
      (hD (x,d)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x (d:Velocity))
    have he (x : X) := restrict_derivative hΦ.continuous hΛ.continuous hd x
    refine contDiff_succ_iff_fderiv.mpr ⟨fun x => (he x).differentiableAt,?_,?_⟩
    · simp
    rw [show fderiv ℝ (restrictSphere hc) =
      (inside X Y) ∘ (restrictSphere hΛ.continuous) by funext x; exact (he x).fderiv]
    have hi : ContDiff ℝ m (inside X Y) := ContinuousLinearMap.contDiff _
    exact hi.comp (ih hΛ.continuous hΛ)

end ParticleFI
end FengWangKac.Boltzmann
