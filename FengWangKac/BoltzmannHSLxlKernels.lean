import FengWangKac.BoltzmannHSLxlProduct

/-! # Spatial translates of compact tests under the projected law -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {m : Measure E} [m.IsAddHaarMeasure]

variable {P : Game A} {q : Localizer m r}

variable {F : E → ℝ} {X : Cloud A Ω T C}
variable {Y : Type} [NormedAddCommGroup Y]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : Ω → Y} {Z : Ω → E} {G : E → Y → ℝ}

open Metric

variable (q : Localizer m r)

omit [BorelSpace E] [FiniteDimensional ℝ E] [m.IsAddHaarMeasure] in
theorem Localizer.vanish (x : E) (h : r < ‖x‖) : q.k x = 0 ∧ fderiv ℝ q.k x = 0 := by
  refine ⟨not_ne_iff.mp fun hx => not_le.mpr h (q.support x hx),?_⟩
  refine fderiv_of_notMem_tsupport ℝ ?_
  have hs : tsupport q.k ⊆ closedBall (0:E) r :=
    closure_minimal (fun x hx => by simpa [mem_closedBall] using q.support x hx)
      isClosed_closedBall
  intro hx
  have hi := hs hx
  rw [mem_closedBall,dist_zero_right] at hi
  exact h.not_ge hi

omit [BorelSpace E] [m.IsAddHaarMeasure] in
theorem Localizer.kernel_bound :
    ∃ K, 0 ≤ K ∧ (∀ z, ‖q.k z‖ ≤ K) ∧
      ∀ z v, ‖fderiv ℝ q.k z v‖ ≤ K*‖v‖ := by
  have h := isCompact_closedBall (0:E) r
  obtain ⟨L,hL⟩ := h.exists_bound_of_continuousOn q.sm.continuous.continuousOn
  obtain ⟨M,hM⟩ := h.exists_bound_of_continuousOn
    (q.sm.continuous_fderiv le_rfl).continuousOn
  refine ⟨max 0 (max L M),le_max_left _ _,fun z => ?_,fun z v => ?_⟩
  · rcases le_or_gt ‖z‖ r with hz | hz
    · exact (hL _ (by simpa [mem_closedBall] using hz)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    rw [(q.vanish z hz).1,norm_zero]
    exact le_max_left _ _
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_or_gt ‖z‖ r with hz | hz
  · exact (hM _ (by simpa [mem_closedBall] using hz)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  rw [(q.vanish z hz).2,norm_zero]
  exact le_max_left _ _

def Localizer.shift (z : E) (y : E) := q.k (y-z)

omit [BorelSpace E] [FiniteDimensional ℝ E] [m.IsAddHaarMeasure] in
theorem Localizer.shift_diff (z y : E) :
    fderiv ℝ (q.shift z) y = fderiv ℝ q.k (y-z) := by
  exact (((q.sm.differentiable le_rfl _).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const z)).fderiv)

theorem Localizer.with_test (hF : Continuous F) (hz : Measurable Z)
    (hr : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ R) :
    Integrable (fun p : Ω × E => F p.2 * q.shift p.2 (Z p.1)) (μ.prod m) := by
  obtain ⟨K,_,hK,_⟩ := q.kernel_bound
  have hp := localization (r := r) (m := m) hF hz hr (integrable_const (1:ℝ))
    (G := fun x v => q.k x*v)
    ((q.sm.continuous.comp continuous_fst).mul continuous_snd)
    (fun x v => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))
    (fun x v hx => by simp [(q.vanish x hx).1])
  simpa only [mul_one,shift] using hp

theorem Localizer.with_response (hF : Continuous F) (hz : Measurable Z)
    (hr : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ R) {B : Ω → E} (hb : Integrable B μ) :
    Integrable (fun p : Ω × E => F p.2 * fderiv ℝ q.k (Z p.1-p.2) (B p.1)) (μ.prod m) := by
  obtain ⟨K,_,_,hK⟩ := q.kernel_bound
  exact localization (r := r) hF hz hr hb (G := fun x v => fderiv ℝ q.k x v)
    (((q.sm.continuous_fderiv le_rfl).comp continuous_fst).clm_apply continuous_snd)
    hK (fun x v hx => by simp [(q.vanish x hx).2])

end Transport
end FengWangKac.Boltzmann
