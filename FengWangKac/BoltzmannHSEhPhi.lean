import FengWangKac.BoltzmannHSEhAxes

/-! # Variational definition of the clipped positive Hessian power -/

noncomputable section
open Real Set
open scoped InnerProductSpace

namespace FengWangKac.Boltzmann.Fisher.Hessian

variable {p t a b : ℝ}
variable {H K : Hess} {e : Axes} {q : coeff}

/-- Positive Hessian power, maximized over orthonormal triples.
For a density `f` it will be applied to `-D² log f`. -/
def phi (p : ℝ) (H : Hess) := sSup (score p H '' axes)

theorem phi_continuous (hp : 0 ≤ p) : Continuous (phi p) :=
  axes_isCompact.continuous_sSup (f := score p) (score_continuous hp)

theorem score_le_phi (hp : 0 ≤ p) (H : Hess) (he : Orthonormal ℝ e) :
    score p H e ≤ phi p H :=
  le_csSup (show BddAbove (score p H '' axes) from
    ⟨3 * ‖H‖ ^ p, by rintro _ ⟨u,hu,rfl⟩; exact score_le hp hu H⟩) ⟨e,he,rfl⟩

theorem phi_nonneg (hp : 0 ≤ p) (H : Hess) : 0 ≤ phi p H := by
  obtain ⟨e,he⟩ := axes_nonempty
  exact (score_nonneg p H e).trans (score_le_phi hp H he)

theorem phi_le (hp : 0 ≤ p) (H : Hess) : phi p H ≤ 3 * ‖H‖ ^ p := by
  refine csSup_le (axes_nonempty.image _) ?_
  rintro _ ⟨e,he,rfl⟩
  exact score_le hp he H

theorem exists_score_eq (hp : 0 ≤ p) (H : Hess) :
    ∃ e : Axes, Orthonormal ℝ e ∧ score p H e = phi p H := by
  have hc : Continuous (score p H) := by
    unfold score
    apply continuous_finset_sum
    intro i _
    have hh : Continuous (fun e : Axes => H (e i) (e i)) :=
      (H.continuous.comp (continuous_apply i)).clm_apply (continuous_apply i)
    exact (hh.max continuous_const).rpow_const fun _ => Or.inr hp
  obtain ⟨e,he,hm⟩ := axes_isCompact.exists_isMaxOn axes_nonempty hc.continuousOn
  refine ⟨e,he,(score_le_phi hp H he).antisymm ?_⟩
  refine csSup_le (axes_nonempty.image _) ?_
  rintro _ ⟨e',he',rfl⟩
  exact hm he'

end FengWangKac.Boltzmann.Fisher.Hessian
