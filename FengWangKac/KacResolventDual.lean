import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-!
# A contractive implicit step on dual observables

The dissipativity estimate on tests need not give a surjective resolvent.
The functional prescribed on its range has norm at most one and extends
to the full space. Neither injectivity nor density of the range is used.
-/

noncomputable section
namespace FengWangKac.KacDual

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup D] [Module ℝ D]

theorem resolvent_step (T G : D →ₗ[ℝ] E) (h : ℝ)
    (hc : ∀ x, ‖T x‖ ≤ ‖T x - h • G x‖)
    (ℓ : E →L[ℝ] ℝ) (hl : ‖ℓ‖ ≤ 1) :
    ∃ ℓ' : E →L[ℝ] ℝ, ‖ℓ'‖ ≤ 1 ∧ ∀ x, ℓ' (T x - h • G x) = ℓ (T x) := by
  let R := T - h • G
  let L := ℓ.toLinearMap.comp T
  have hb (x : D) : ‖L x‖ ≤ ‖R x‖ := by
    refine (ℓ.le_opNorm (T x)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans (hc x)
  obtain ⟨s,hs⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  have hr (u : LinearMap.range R) : R (s u) = u :=
    congrArg Subtype.val (DFunLike.congr_fun hs u)
  have he (x : D) : L (s (R.rangeRestrict x)) = L x := by
    have h' := hb (s (R.rangeRestrict x) - x)
    rw [map_sub,map_sub,hr] at h'
    change ‖L (s (R.rangeRestrict x)) - L x‖ ≤ ‖R x - R x‖ at h'
    rw [sub_self,norm_zero,Real.norm_eq_abs,abs_nonpos_iff,sub_eq_zero] at h'
    exact h'
  have hB (u : LinearMap.range R) : ‖(L.comp s) u‖ ≤ 1 * ‖u‖ := by
    rw [one_mul]
    have h' := hb (s u)
    rw [hr] at h'
    exact h'
  obtain ⟨g,hg,hn⟩ := Real.exists_extension_norm_eq (LinearMap.range R)
    ((L.comp s).mkContinuous 1 hB)
  exact ⟨g,hn.trans_le ((L.comp s).mkContinuous_norm_le zero_le_one hB),
    fun x => (hg (R.rangeRestrict x)).trans (he x)⟩

end FengWangKac.KacDual
