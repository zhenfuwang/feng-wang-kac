import FengWangKac.LandauUpperTrace
import FengWangKac.HigherTraceScore
import FengWangKac.HigherConversion

/-! # Local Landau estimates with a one-sided initial Hessian bound -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.LandauUpperTrace

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}

theorem score (h : LandauUpperTrace a u) :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) :=
  h.trace.score_continuous h.initial h.classical.choose_spec h.smooth h.pos

theorem log_diff (h : LandauUpperTrace a u) (t : ℝ) (ht : 0 ≤ t) :
    Differentiable ℝ (logDensity (u t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h.initial.log_diff
  · exact ((h.classical.choose_spec.space t ht).differentiable (by simp)).log
      fun v => (h.pos t ht.le v).ne'

theorem gradient_diff (h : LandauUpperTrace a u) (t : ℝ) (ht : 0 ≤ t) :
    Differentiable ℝ (logGradient (u t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h.initial.gradient_diff
  · exact (contDiff_logGradient (h.pos t ht.le)
      (h.classical.choose_spec.space t ht)).differentiable le_rfl

theorem local_inputs (h : LandauUpperTrace a u) : LocalLandauInputs a u := by
  have hf := h.classical.choose_spec
  have hu := hf.local_upper_of_local_norms h.initial h.local_norms
  have hm := hf.mass_of_local_upper h.initial h.smooth hu
  refine ⟨h.initial,h.classical,h.smooth,?_⟩
  intro T hT
  obtain ⟨l,hl,L,hL,hp⟩ := hf.profiles_of_local_upper h.initial hm hu T hT.le
  obtain ⟨G,hG,hgrad⟩ :=
    LocalBernstein.finite_gradient_bound h.initial hf h.smooth h.score h.pos hl hL hp
  obtain ⟨B,hB,hH⟩ := LocalBernstein.ratio_bound_of_trace hl hL hG.le
    (initialRatioBound_pos a).le hf h.smooth (fun t ht => h.pos t ht.le)
    h.trace (fun v => (h.initial.ratio_lt v).le) hp hgrad
  refine ⟨l,hl,L,hL,G,√B + G^2,hp,?_⟩
  intro t ht htT
  have h₁ := hgrad t ht.le htT
  have h₂ := hH t ht.le htT
  exact ⟨hG.le,by positivity,h.gradient_diff t ht.le,h₁,fun v =>
    Higher.logHessian_bound_of_ratio (h.pos t ht.le) (h.log_diff t ht.le) (h.gradient_diff t ht.le)
      (h₁ v) (h₂ v)⟩

end FengWangKac.LandauUpperTrace
