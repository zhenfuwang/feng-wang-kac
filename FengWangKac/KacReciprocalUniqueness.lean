import FengWangKac.KacReciprocalRigidity
import FengWangKac.KacPerturbationWeight

/-!
# Uniqueness against a locally bounded particle solution

A weighted difference can be added to the stationary
Maxwellian while preserving nonnegativity. Only the subtracted solution needs a local
upper bound, since the other density contributes a nonnegative term.
Applying reciprocal rigidity to this perturbation gives uniqueness on
each sublevel of total energy and then on the full configuration space.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

variable {N : ℕ} {F G : ℝ → Configuration N → ℝ}

namespace KacPerturbation

theorem perturb_nonneg_of_upper {K R : ℝ} (hK : 0 < K)
    (hf : IsWeakKacSolution F) (hg : IsWeakKacSolution G)
    (hG : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, energy V ≤ R+1 → G t V ≤ K)
    (s : ℝ) (hs : 0 ≤ s) :
    ∀ᵐ V ∂volume, 0 ≤ perturb (weight N R K) F G s V := by
  filter_upwards [hf.nonneg s hs, hg.nonneg s hs, hG s hs] with V hp hq hb
  have hM := tensorDensity_pos maxwellian_pos V
  have hw : 0 ≤ weight N R K (energy V) := by
    rw [weight, ← tensorDensity_maxwellian]
    exact div_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hM.le) (by positivity)
  exact sub_nonneg.mpr ((weight_bound hK V hq hb).2.trans
    ((half_le_self hM.le).trans (le_add_of_nonneg_right (mul_nonneg hw hp))))

end KacPerturbation

open KacPerturbation

/-- Given contraction for weak solutions, it suffices to bound the comparison
solution on each energy sublevel. No bound is imposed on the first solution. -/
theorem unique_of_reciprocal_contraction
    (hcontr : ∀ U : ℝ → Configuration N → ℝ, IsWeakKacSolution U → ReciprocalContraction U)
    (hF : IsWeakKacSolution F) (hG : IsWeakKacSolution G) (bG : EnergyLocallyBounded G)
    (h₀ : F 0 =ᵐ[volume] G 0) (t : ℝ) (ht : 0 ≤ t) :
    F t =ᵐ[volume] G t := by
  have hR (R : ℕ) : ∀ᵐ V ∂volume, energy V ≤ R → F t V = G t V := by
    obtain ⟨K,hK,hg⟩ := bG (R+1)
    have hw := weak hF hG h₀ (weight_smooth N R K) (weighted_integrable hK hF)
      (perturb_nonneg_of_upper hK hF hG hg)
    filter_upwards [(hcontr _ hw).rigid hw (initial _ h₀) t ht] with V hV hv
    unfold perturb at hV
    exact mul_left_cancel₀ (KacPerturbation.weight_pos hK V hv).ne' (by linarith only [hV])
  filter_upwards [ae_all_iff.mpr hR] with V hV
  exact hV ⌈energy V⌉₊ (Nat.le_ceil _)

end FengWangKac
