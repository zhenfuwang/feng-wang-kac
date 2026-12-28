import FengWangKac.LandauStageContact

/-! # Local curvature scale in the unregularized data -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

open SmoothProfile

def curvature (a : InitialBounds) (f : Velocity → ℝ) (x : Velocity) :=
  (a.L₂+a.L₁^2)*bracket x^2*f x

theorem curvature_pos (hf : Admissible a f) (x : Velocity) : 0 < curvature a f x := by
  have := hf.pos x
  have := a.hessian_pos
  have := bracket_pos x
  unfold curvature
  positivity

theorem curvature_local (hf : Admissible a f) (x : Velocity) :
    ∃ r > 0, ∀ y, ‖y-x‖ ≤ r → ∀ z ∈ closedBall y r,
      curvature a f z ≤ 2*curvature a f x := by
  have hc : Continuous (curvature a f) := by
    have := hf.continuous
    unfold curvature bracket
    fun_prop
  have h := curvature_pos hf x
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt (x := x) |>.preimage_mem_nhds
      (gt_mem_nhds (show curvature a f x < 2*curvature a f x by linarith)))
  refine ⟨δ/3,by positivity,fun y hy z hz => le_of_lt (hd (a := z) ?_)⟩
  rw [mem_ball]
  rw [mem_closedBall] at hz
  rw [← dist_eq_norm] at hy
  linarith only [dist_triangle z y x,hz,hy,hδ]

theorem average_curvature (hf : Admissible a f) (hn : SmoothProfile.radius n ≤ r)
    (he : ∀ z ∈ closedBall y r, curvature a f z ≤ 2*curvature a f x) :
    ‖fderiv ℝ (gradient (average n f)) y‖ ≤ derivativeMass * (2*curvature a f x) := by
  rw [gradient_average (initial_c1 hf)]
  have hh := derivative_error (InitialBernstein.gradient_continuous hf.toInitialControl) n y 0
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (curvature_pos hf x).le) (fun z hz => by
      rw [ContinuousLinearMap.zero_apply,sub_zero]
      have hs := shift_le n y z hz
      exact (hf.lip y r _ he _
        (by rw [mem_closedBall,dist_eq_norm]; exact hs.trans hn) y
          (mem_closedBall_self ((SmoothProfile.radius_pos n).le.trans hn))).trans
            (mul_le_mul_of_nonneg_left hs (by have := curvature_pos hf x; positivity)))
  rwa [sub_zero] at hh

end Stage

end Landau

end FengWangKac
