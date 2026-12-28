import FengWangKac.BoltzmannAppendixMixture
import FengWangKac.BoltzmannThermal

/-! # Normalizing a potential with quadratic lower growth -/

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

def partition (ψ : Velocity → ℝ) := ∫ v, exp (-ψ v)

def law (ψ : Velocity → ℝ) (v : Velocity) := (partition ψ)⁻¹ * exp (-ψ v)

def Admissible (f : Velocity → ℝ) := ∃ C a L, Datum f C a L

structure Potential (ψ : Velocity → ℝ) (c a L : ℝ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  decay : 0 < a
  nonneg : 0 ≤ L
  lower : ∀ v, a*‖v‖^2-c ≤ ψ v
  first : ∀ v, ‖fderiv ℝ ψ v‖ ≤ L * bracket v
  second : ∀ v, ‖fderiv ℝ (fderiv ℝ ψ) v‖ ≤ L * bracket v^2

theorem Potential.upper (h : Potential ψ c a L) (v : Velocity) :
    exp (-ψ v) ≤ bell (exp c) a v := by
  rw [bell,← exp_add,exp_le_exp]
  linarith only [h.lower v]

theorem Potential.positive (h : Potential ψ c a L) : 0 < partition ψ := by
  have hc := h.smooth.continuous.neg.rexp
  have hi : Integrable (fun v => exp (-ψ v)) := by
    refine ((gaussian_integrable_velocity h.decay).const_mul (exp c)).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact h.upper v
  exact integral_pos_of_integrable_nonneg_nonzero hc hi
    (fun _ => (exp_pos _).le) (exp_pos (-ψ 0)).ne'

theorem Potential.density (h : Potential ψ c a L) : PositiveDensity (law ψ) := by
  refine ⟨fun v => mul_pos (inv_pos.mpr h.positive) (exp_pos _),?_⟩
  unfold law
  rw [integral_const_mul]
  exact inv_mul_cancel₀ h.positive.ne'

theorem Potential.gradient (h : Potential ψ c a L) :
    fderiv ℝ (logDensity (law ψ)) = fun v => -fderiv ℝ ψ v := by
  have he : logDensity (law ψ) = fun v => log (partition ψ)⁻¹ - ψ v := by
    funext v
    rw [logDensity,law,Real.log_mul (inv_ne_zero h.positive.ne') (exp_pos _).ne',
      Real.log_exp,sub_eq_add_neg]
  funext v
  rw [he]
  exact ((h.smooth.differentiable (by norm_num) v).hasFDerivAt.const_sub _).fderiv

theorem Potential.datum (h : Potential ψ c a L) :
    Datum (law ψ) ((partition ψ)⁻¹ * exp c) a L := by
  have hp := inv_pos.mpr h.positive
  refine ⟨h.density,contDiff_const.mul h.smooth.neg.exp,mul_pos hp (exp_pos _),h.decay,
    h.nonneg,fun v => ?_,fun v => ?_,fun v => ?_⟩
  · rw [law,bell,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.upper v) hp.le
  · rw [h.gradient,norm_neg]
    exact h.first v
  · rw [h.gradient,fderiv_fun_neg]
    exact (norm_neg (fderiv ℝ (fderiv ℝ ψ) v)).trans_le (h.second v)

end Examples

end FengWangKac.Boltzmann
