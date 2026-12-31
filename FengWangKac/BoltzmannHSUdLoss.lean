import FengWangKac.BoltzmannHSUdTent
import FengWangKac.BoltzmannContinuationVolume

/-! # An explicit damping term from a ball of recoil displacements -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
def floor (c A : ℝ) (v : Velocity) := c * exp (-(2*A)*(‖v‖^2+1))

theorem floor_pos (hc : 0 < c) (A : ℝ) (v : Velocity) : 0 < floor c A v :=
  mul_pos hc (exp_pos _)

theorem partner_floor (hf : TwoGaussians f c C a A) (v : Velocity) (hX : |X.1| ≤ 1) :
    floor c A v ≤ f (partner v X) := by
  have hu : ‖partner v X‖ ≤ ‖v‖+1 :=
    (norm_sub_le v (spoke X 0)).trans (add_le_add le_rfl ((spoke_norm X 0).le.trans hX))
  have hv : ‖partner v X‖^2 ≤ 2*(‖v‖^2+1) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg (‖v‖-1)]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -(2*A)*(‖v‖^2+1) ≤ -A*‖partner v X‖^2 by
      linarith only [mul_le_mul_of_nonneg_left hv hf.exponent.le])) hf.lower_pos.le).trans
        (hf.lower _)

theorem loss_point (hf : TwoGaussians f c C a A) (hn : ∀ w, 0 ≤ f w)
    (hm : ∀ w, cube x y z f w ≤ cube x y z f v) (hγ : VerySoft γ)
    (s : ℝ) (X : Spin) :
    floor c A v * (Spread.weight γ X *
      defect (cube x y z f) v (tan (s/2)) (spoke X (π/2))) ≤ loss x y z f v s X := by
  have hc := floor_pos hf.lower_pos A v
  have hx : ‖spoke X (π/2)‖ = |X.1| := spoke_norm _ _
  rcases le_total |X.1| 1 with ht|ht
  · have hw : Spread.weight γ X ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) ht (by linarith [hγ.2])
    have hi : Spread.weight γ X * tent (spoke X (π/2)) ≤ 1 :=
      mul_le_one₀ hw (tent_nonneg _) (tent_le _)
    have he := (mul_le_of_le_one_right hc.le hi).trans (partner_floor hf v ht)
    have hj := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (hm (v+recoil s X)))
    unfold defect loss
    unfold recoil spinTangent at hj ⊢
    exact (le_of_eq (by ring)).trans (hj.trans_eq (mul_comm _ _))
  rw [defect,tent_zero (ht.trans hx.ge),zero_mul,mul_zero,mul_zero]
  exact loss_nonneg hn hm _ _

theorem loss_lower (hf : Data f M C a) (ht : TwoGaussians f c B r A)
    (m : Mesh x y z h) (hm : ∀ w, cube x y z f w ≤ cube x y z f v)
    (hγ : VerySoft γ) (hs : FoldAngle s) (hδ : 2*h ≤ δ) (hband : δ ≤ s) :
    floor c A v * (mass*cube x y z f v - 8192*(h/δ)*(M*h^2)*polynomialMass) ≤
      ∫ X, loss x y z f v s X ∂spinLaw γ := by
  have hu := Continuation.tan_lower hs
  have h₀ := m.scale.1
  have hδ₀ : 0 < δ := by linarith
  have hj : 0 < tan (s/2) := by linarith
  let g := defect (cube x y z f) v (tan (s/2))
  have hg : Measurable g := by
    have hc := cube_cont hf.second.continuous x y z
    unfold g defect
    fun_prop
  obtain ⟨hi,he⟩ := Spread.compensate γ (π/2) hg
    (defect_int (cube_cont hf.second.continuous _ _ _) _ _)
  refine le_trans ?_ (integral_mono (hi.const_mul (floor c A v)) (loss_int hf hγ m v s)
    (loss_point ht hf.background.nonneg hm hγ s))
  rw [integral_const_mul,he]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (tent_average hf.second m (show h ≤ tan (s/2) by linarith) v)) (floor_pos ht.lower_pos _ _).le
  have hr : h / tan (s/2) ≤ 2 * (h/δ) := by
    field_simp
    linarith
  have hM := hf.ctrl.pos
  have hp := polynomialMass_nonneg
  have hx := mul_le_mul_of_nonneg_right hr (show 0 ≤ M*h^2*polynomialMass by positivity)
  exact sub_le_sub_left (by linarith only [hx]) _

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
