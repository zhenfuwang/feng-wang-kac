import FengWangKac.LandauCutHomogeneous

/-! # Compact normalization for simultaneous control of all smoothing lengths -/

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

def sphereSet := {p : ℝ × Velocity | p.1^2+‖p.2‖^2 = 1}

theorem compact_sphereSet : IsCompact sphereSet := by
  have h : IsClosed sphereSet := isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_closedBall (0:ℝ × Velocity) 1).of_isClosed_subset h ?_
  rintro ⟨s,z⟩ hs
  change s^2 + ‖z‖^2 = 1 at hs
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  exact ⟨⟨by nlinarith [sq_nonneg ‖z‖],by nlinarith [sq_nonneg ‖z‖]⟩,by nlinarith [sq_nonneg s]⟩

theorem sphere_normalize (he : 0 < ε) (z : Velocity) :
    (ε / radius ε z,(radius ε z)⁻¹ • z) ∈ sphereSet := by
  have hh := radius_pos he z
  change (ε / radius ε z)^2 + ‖(radius ε z)⁻¹ • z‖^2 = 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp
  linarith [radius_sq ε z]

theorem word_smooth_at {z : ℝ × Velocity} (I : Word)
    (h : ContDiffAt ℝ ∞ (Function.uncurry u) z) :
    ContDiffAt ℝ ∞ (fun w : ℝ × Velocity => partialD I (u w.1) w.2) z := by
  induction I with
  | nil => exact h
  | cons i I ih =>
    let F := fun p : ℝ × Velocity => partialD I (u p.1)
    have hs : ContDiffAt ℝ ∞ (Function.uncurry F) (z,z.2) :=
      ih.comp (z,z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hd := ContDiffAt.fderiv (f := F) (g := Prod.snd) (x₀ := z) (m := ∞)
      hs contDiffAt_snd (by simp)
    exact hd.clm_apply contDiffAt_const

theorem kernel_sphere (p q : Velocity) (I : Word) :
    ContinuousOn (fun a : ℝ × Velocity => partialD I (kernel a.1 p q) a.2) sphereSet := by
  intro a ha
  refine (word_smooth_at (u := fun s => kernel s p q) I ?_).continuousAt.continuousWithinAt
  have h : a.1^2 + ‖a.2‖^2 = 1 := ha
  have hr : ContDiffAt ℝ ∞ (fun b : ℝ × Velocity => radius b.1 b.2) a :=
    ((contDiffAt_fst.pow 2).add (contDiffAt_snd.norm_sq ℝ)).sqrt (by exact h ▸ one_ne_zero)
  have hh : radius a.1 a.2 = 1 := by simp [radius,h]
  exact ((hr.pow 3).inv (by simp [hh])).mul
    (((cross_smooth p).comp contDiff_snd).contDiffAt.inner ℝ
      ((cross_smooth q).comp contDiff_snd).contDiffAt)

end Cut

end Landau

end FengWangKac
