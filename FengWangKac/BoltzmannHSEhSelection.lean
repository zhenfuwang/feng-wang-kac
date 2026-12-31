import FengWangKac.BoltzmannHSEhChoose
import FengWangKac.BoltzmannHSEhSupport

/-! # Borel frames and maximizing coefficients for a continuous matrix field -/

noncomputable section
open Real Set
open scoped InnerProductSpace

namespace FengWangKac.Boltzmann.Fisher.Hessian

variable {p t a b : ℝ}

variable {H : Velocity → Hess}

theorem clip_continuous (hH : Continuous H) :
    Continuous (fun z : Velocity × Axes => clip (H z.1) z.2) := by
  apply continuous_pi
  intro i
  have hi : Continuous (fun z : Velocity × Axes => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact (((hH.comp continuous_fst).clm_apply hi).clm_apply hi).max continuous_const

/-- The variational formula can be maximized simultaneously at all velocities
with measurable dependence on the velocity, including at repeated eigenvalues. -/
theorem measurable_maximizer (hp : 1 < p) (hH : Continuous H) :
    ∃ (E : Velocity → Axes) (q : Velocity → coeff),
      Measurable E ∧ Measurable q ∧ ∀ v, Maximizer p (H v) (E v) (q v) := by
  have hp₀ := zero_le_one.trans hp.le
  letI : CompactSpace ↥axes := isCompact_iff_compactSpace.mp axes_isCompact
  letI : Nonempty ↥axes := axes_nonempty.to_subtype
  let R (v : Velocity) (e : ↥axes) := score p (H v) e.val = phi p (H v)
  have hr : IsClosed {z : Velocity × ↥axes | R z.1 z.2} := by
    have hh : Continuous (fun z : Velocity × ↥axes => score p (H z.1) z.2.val) := by
      apply continuous_finset_sum
      intro i _
      have hi : Continuous (fun z : Velocity × ↥axes => z.2.val i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
      exact ((((hH.comp continuous_fst).clm_apply hi).clm_apply hi).max
        continuous_const).rpow_const fun _ => Or.inr hp₀
    exact isClosed_eq hh ((phi_continuous hp₀).comp (hH.comp continuous_fst))
  have hx (v : Velocity) : ∃ e, R v e := by
    obtain ⟨e,he,hm⟩ := exists_score_eq hp₀ (H v)
    exact ⟨⟨e,he⟩,hm⟩
  obtain ⟨E,hE,he⟩ := Selection.measurable_choice hr hx
  have hm : Measurable (fun v => (E v).val) := measurable_subtype_coe.comp hE
  refine ⟨_,fun v => clip (H v) (E v).val,hm,
    (clip_continuous hH).measurable.comp (measurable_id.prodMk hm),fun v => ?_⟩
  exact ⟨(E v).property,rfl,(value_clip hp _ _).trans (he v)⟩

end FengWangKac.Boltzmann.Fisher.Hessian
