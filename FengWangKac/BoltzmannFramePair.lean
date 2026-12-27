import FengWangKac.BoltzmannFrameLaw
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Frame averages of a pair depend only on its Gram matrix -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Submodule

theorem pair_frame {x y u v : Velocity} (h : ‖x‖ = ‖u‖) (h' : ‖y‖ = ‖v‖)
    (he : ⟪x,y⟫_ℝ = ⟪u,v⟫_ℝ) :
    ∃ U : Frame, frameMap U x = u ∧ frameMap U y = v := by
  let R : Orthogonal := reflection (ℝ ∙ (x - u))ᗮ
  let S : Orthogonal := reflection (ℝ ∙ (R y - v))ᗮ
  have hR : R x = u := reflection_sub h
  have hS : S u = u := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right]
    exact sub_eq_zero.mpr (by rw [← hR,R.inner_map_map,he,hR])
  obtain ⟨U,hU⟩ := frame_surjective (R.trans S)
  refine ⟨U,?_⟩
  rw [hU]
  change S (R x) = u ∧ S (R y) = v
  have hs : S (R y) = v := reflection_sub (v := R y) (w := v) ((R.norm_map y).trans h')
  exact ⟨(congrArg S hR).trans hS,hs⟩

theorem frame_lintegral {x y u v : Velocity} (h : ‖x‖ = ‖u‖) (h' : ‖y‖ = ‖v‖)
    (he : ⟪x,y⟫_ℝ = ⟪u,v⟫_ℝ) (F : Velocity → Velocity → ℝ≥0∞) :
    (∫⁻ U, F (frameMap U x) (frameMap U y) ∂uniformFrame) =
      ∫⁻ U, F (frameMap U u) (frameMap U v) ∂uniformFrame := by
  obtain ⟨V,rfl,rfl⟩ := pair_frame h h' he
  exact (lintegral_mul_right_eq_self (μ := uniformFrame)
    (fun U => F (frameMap U x) (frameMap U y)) V).symm

theorem frame_integral {x y u v : Velocity} (h : ‖x‖ = ‖u‖) (h' : ‖y‖ = ‖v‖)
    (he : ⟪x,y⟫_ℝ = ⟪u,v⟫_ℝ) (F : Velocity → Velocity → ℝ) :
    (∫ U, F (frameMap U x) (frameMap U y) ∂uniformFrame) =
      ∫ U, F (frameMap U u) (frameMap U v) ∂uniformFrame := by
  obtain ⟨V,rfl,rfl⟩ := pair_frame h h' he
  exact (integral_mul_right_eq_self (μ := uniformFrame)
    (fun U => F (frameMap U x) (frameMap U y)) V).symm

def rotate (U : Frame) := turn (frameMap U)

theorem rotate_continuous :
    Continuous (fun p : Frame × Direction => rotate p.1 p.2) :=
  (frame_apply_continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem rotate_lintegral (h : dot e d = dot σ τ) (F : Direction → Direction → ℝ≥0∞) :
    (∫⁻ U, F (rotate U e) (rotate U d) ∂uniformFrame) =
      ∫⁻ U, F (rotate U σ) (rotate U τ) ∂uniformFrame := by
  obtain ⟨V,hV,hW⟩ := pair_frame ((unit_norm e).trans (unit_norm σ).symm)
    ((unit_norm d).trans (unit_norm τ).symm) h
  have he : rotate V e = σ := Subtype.ext hV
  have hd : rotate V d = τ := Subtype.ext hW
  rw [← he,← hd]
  exact (lintegral_mul_right_eq_self (μ := uniformFrame)
    (fun U => F (rotate U e) (rotate U d)) V).symm

end FengWangKac.Boltzmann
