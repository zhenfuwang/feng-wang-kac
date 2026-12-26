import FengWangKac.ShortCeiling
import FengWangKac.LocalLandauFiniteProfile

/-!
# An initial Gaussian upper envelope independent of derivatives

On the short interval where the ceiling is twice the initial ceiling,
mass one bounds the diffusion matrix. The widening Gaussian then gives
a common envelope depending only on the upper parameter in Assumption 1.2.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac.LocalLandauInputs
open MomentGrowth

theorem short_gaussian {L : ℝ} (hL : 0 < L) :
    ∃ A > (0:ℝ), ∃ α > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → t ≤ 1/(64*π*L) →
        ∀ v, u t v ≤ A * exp (-α * ‖v‖^2) := by
  let T := 1/(64*π*L)
  let K := 2*L
  let C := MomentCoefficient.upper K
  have hT : 0 ≤ T := by unfold T; positivity
  have hK : 0 < K := mul_pos zero_lt_two hL
  have hC : 0 < C := MomentCoefficient.upper_pos hK.le
  refine ⟨exp (decay K C * T) * L,by positivity,beta L C T,beta_pos hL hC hT,?_⟩
  intro a ha u h t ht htT v
  obtain ⟨σ,hs⟩ := h.classical
  have hb (s : ℝ) (hs' : 0 ≤ s) (hsT : s ≤ T) (w) : u s w ≤ K :=
    h.short_ceiling hL ha.le s hs' hsT w
  have hi (w) : u 0 w ≤ L * exp (-‖w‖^2/L) := by
    simpa only [ha] using h.initial.gaussian w
  have hc (s : ℝ) (hs' : 0 < s) (hsT : s ≤ T) (w p : Velocity) :
      frameQuadratic (σ s w) p ≤ C * ‖p‖ ^ 2 := by
    rw [hs.factor s hs']
    exact (MomentCoefficient.estimates hK.le (hs.nonneg s hs'.le)
      (h.mass s hs'.le) (hb s hs'.le hsT) w p).1
  apply (widening_bound_until hs hK hL hC hb hi hc t ht htT v).trans
  rw [mul_assoc]
  have hβ : beta L C T ≤ beta L C t :=
    inv_anti₀ (add_pos_of_pos_of_nonneg hL (mul_nonneg (by positivity) ht))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left htT (by positivity)))
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT
    (by unfold decay; positivity))) ?_ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (sq_nonneg _))) hL.le

end FengWangKac.LocalLandauInputs
