import FengWangKac.BoltzmannExamplesPotential
import FengWangKac.BoltzmannPacketScore

/-! # A non-Gaussian radial datum with a strict gap between the comparison exponents -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Examples
open Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}

open Packets

def radial (v : Velocity) := ‖v‖^2 + bracket v

theorem radial_formula (v : Velocity) : radial v = 1*‖v‖^2 + root 1 v := by
  simp [radial,bracket,root]

theorem radial_gradient : fderiv ℝ radial = fun v => -scoreForm 1 1 v := by
  funext v
  rw [funext radial_formula]
  refine (((norm_squared_deriv v).const_mul 1).add (root_deriv 1 v)).fderiv.trans ?_
  ext y
  simp [scoreForm,Packets.slope]
  ring

theorem radial_potential : Potential radial 0 1 4 := by
  refine ⟨?_,one_pos,by norm_num,fun v => ?_,fun v => ?_,fun v => ?_⟩
  · rw [funext radial_formula]
    exact (contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ))).add ((root_smooth 1).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
  · simp only [radial,one_mul,sub_zero]
    exact le_add_of_nonneg_right (bracket_pos v).le
  · rw [radial_gradient,norm_neg]
    refine (score_norm zero_le_one zero_le_one v).trans ?_
    linarith only [norm_le_bracket v,bracket_ge_one v]
  · rw [radial_gradient,fderiv_fun_neg]
    refine (norm_neg (fderiv ℝ (scoreForm 1 1) v)).trans_le
      ((score_deriv_norm zero_le_one 1 v).trans ?_)
    rw [bracket_sq]
    linarith only [sq_nonneg ‖v‖]

theorem radial_data : Datum (law radial) (partition radial)⁻¹ 1 4 := by
  simpa only [exp_zero,mul_one] using radial_potential.datum

theorem radial_bounds :
    TwoGaussians (law radial) ((partition radial)⁻¹*exp (-1)) (partition radial)⁻¹ 1 (3/2) := by
  have hp := radial_data.amplitude
  refine ⟨mul_pos hp (exp_pos _),hp,one_pos,by norm_num,fun v => ?_,radial_data.upper⟩
  rw [bell,law,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hp.le
  unfold radial
  linarith only [sq_nonneg (bracket v-1),bracket_sq v]

end Examples

end FengWangKac.Boltzmann
