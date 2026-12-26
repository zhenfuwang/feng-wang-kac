import FengWangKac.SharpCommon

/-!
# A Lipschitz representative from translation bounds

The exceptional set for an increment may depend on its direction.
Fubini converts this information into a two-point inequality on a
single set of full measure, after which a Lipschitz extension suffices.
-/

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace FengWangKac.Sharp.Common

theorem everywhere_le {f g : Velocity → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : f ≤ᵐ[volume] g) (v : Velocity) : f v ≤ g v :=
  closure_minimal (Subset.rfl) (isClosed_le hf hg) (Measure.dense_of_ae h v)

theorem lipschitz_repr {f : Velocity → ℝ} (hf : Integrable f) (K : ℝ≥0)
    (h : ∀ w, ∀ᵐ v ∂volume, |f (v+w) - f v| ≤ K * ‖w‖) :
    ∃ g, LipschitzWith K g ∧ g =ᵐ[volume] f := by
  let g := hf.aemeasurable.mk f
  have hg : Measurable g := hf.aemeasurable.measurable_mk
  have he : f =ᵐ[volume] g := hf.aemeasurable.ae_eq_mk
  have hw : ∀ᵐ w ∂volume, ∀ᵐ v ∂volume, |g (v+w) - g v| ≤ K * ‖w‖ := by
    refine ae_of_all _ fun w => ?_
    have hx : ∀ᵐ v ∂volume, f (v+w) = g (v+w) :=
      (measurePreserving_add_right volume w).quasiMeasurePreserving.ae he
    filter_upwards [he,hx,h w] with v hv hv' hs
    rwa [← hv,← hv']
  have hv : ∀ᵐ v ∂volume, ∀ᵐ w ∂volume, |g (v+w) - g v| ≤ K * ‖w‖ := by
    refine (Measure.ae_ae_comm (p := fun w v => |g (v+w) - g v| ≤ K * ‖w‖) ?_).mp hw
    apply measurableSet_le <;> fun_prop
  let S := {x : Velocity | ∀ᵐ z ∂volume, dist (g z) (g x) ≤ K * dist z x}
  have hs : ∀ᵐ x ∂volume, x ∈ S := by
    filter_upwards [hv] with x hx
    have hy := (measurePreserving_add_right volume (-x)).quasiMeasurePreserving.ae hx
    change ∀ᵐ z ∂volume, dist (g z) (g x) ≤ K * dist z x
    filter_upwards [hy] with z hz
    simpa [Real.dist_eq,dist_eq_norm,sub_eq_add_neg,add_comm x,add_assoc] using hz
  have hl : LipschitzOnWith K g S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hu : ∀ᵐ z ∂volume, dist (g x) (g y) ≤ K * dist z x + K * dist z y := by
      filter_upwards [show ∀ᵐ z ∂volume, dist (g z) (g x) ≤ K * dist z x from hx,
        show ∀ᵐ z ∂volume, dist (g z) (g y) ≤ K * dist z y from hy] with z h₁ h₂
      rw [dist_comm (g z)] at h₁
      exact (dist_triangle (g x) (g z) (g y)).trans (add_le_add h₁ h₂)
    have hh := everywhere_le (f := fun _ => dist (g x) (g y))
      (g := fun z => K * dist z x + K * dist z y) continuous_const (by fun_prop) hu x
    simpa using hh
  obtain ⟨G,hG,hg'⟩ := hl.extend_real
  refine ⟨G,hG,?_⟩
  filter_upwards [he,hs] with x hx hx'
  exact (hg' hx').symm.trans hx.symm

end FengWangKac.Sharp.Common
