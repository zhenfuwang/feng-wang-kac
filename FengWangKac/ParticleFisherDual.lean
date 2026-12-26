import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Representation of a bounded distribution on a Hilbert space

A test space may map non-injectively into a Hilbert space. Its
functional descends to the image because it is bounded by the norm
of the image. Hahn–Banach followed by the Hilbert space Riesz theorem
represents that functional without increasing the bound.
-/

noncomputable section
open InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.ParticleFisher

theorem represent {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] ℝ) {I : ℝ}
    (hI : 0 ≤ I) (hb : ∀ x, ‖L x‖ ≤ I * ‖T x‖) :
    ∃ y : H, ‖y‖ ≤ I ∧ ∀ x, ⟪y,T x⟫_ℝ = L x := by
  obtain ⟨s,hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hr (u : LinearMap.range T) : T (s u) = u :=
    congrArg Subtype.val (DFunLike.congr_fun hs u)
  have hL (x : E) : L (s (T.rangeRestrict x)) = L x := by
    have h := hb (s (T.rangeRestrict x) - x)
    rw [map_sub,map_sub,hr] at h
    change ‖L (s (T.rangeRestrict x)) - L x‖ ≤ I * ‖T x - T x‖ at h
    rw [sub_self,norm_zero,mul_zero,Real.norm_eq_abs,abs_nonpos_iff,sub_eq_zero] at h
    exact h
  have hB (u : LinearMap.range T) : ‖(L.comp s) u‖ ≤ I * ‖u‖ := by
    have h := hb (s u)
    rw [hr] at h
    exact h
  obtain ⟨ℓ,he,hn⟩ := Real.exists_extension_norm_eq (LinearMap.range T)
    ((L.comp s).mkContinuous I hB)
  refine ⟨(toDual ℝ H).symm ℓ,?_,fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,hn]
    exact (L.comp s).mkContinuous_norm_le hI hB
  · rw [toDual_symm_apply]
    exact (he (T.rangeRestrict x)).trans (hL x)

end FengWangKac.ParticleFisher
