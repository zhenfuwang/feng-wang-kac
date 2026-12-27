import FengWangKac.SharpLowerQuadratic
import FengWangKac.SharpInitialData

/-! # Gaussian data with arbitrary non-scalar precision -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}
open InnerProductSpace

/-- A is minus one half of the precision operator. The additive constant
in the exponent is fixed by the probability normalization. -/
structure Anisotropic (A : Velocity →L[ℝ] Velocity) (f : Velocity → ℝ) : Prop where
  symm : Symmetric A
  negative : ∀ v, v ≠ 0 → quad A v < 0
  nonScalar : NonScalar A
  shape : ∃ c : ℝ, ∀ v, f v = exp (quad A v + c)
  mass : (∫ v, f v) = 1
  energy : (∫ v, ‖v‖^2 * f v) = 3

theorem quad_decay (ha : ∀ v, v ≠ 0 → quad A v < 0) :
    ∃ a > (0:ℝ), ∀ v, quad A v ≤ -a * ‖v‖^2 := by
  have hs (x : Velocity) (hx : x ≠ 0) :
      ‖x‖⁻¹ • x ∈ Metric.sphere (0:Velocity) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨x,hx⟩ := exists_ne (0:Velocity)
  obtain ⟨e,he,hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn ⟨_,hs x hx⟩
    (continuous_quad A).continuousOn
  have hn : e ≠ 0 := by intro hz; simp [hz] at he
  refine ⟨-quad A e,neg_pos.mpr (ha e hn),fun v => ?_⟩
  rw [neg_neg]
  by_cases hv : v = 0
  · simp [hv,quad]
  have hb : quad A (‖v‖⁻¹ • v) ≤ quad A e := hmax (hs v hv)
  rw [quad,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow,
    inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) _),mul_comm _ (quad A e)] at hb
  exact hb

namespace Anisotropic

variable (h : Anisotropic A f)
include h

theorem positive (v : Velocity) : 0 < f v := by
  obtain ⟨c,hc⟩ := h.shape
  rw [hc]
  exact exp_pos _

theorem score : logGradient f = gradient (quad A) := by
  obtain ⟨c,hc⟩ := h.shape
  have hl : logDensity f = fun v => quad A v + c := by
    ext v
    rw [logDensity,hc,log_exp]
  funext v
  rw [logGradient,hl,gradient,gradient,fderiv_add_const]

theorem linear : logGradient f = ⇑((2:ℝ) • A) := by
  funext v
  rw [h.score,h.symm.gradient_eq,ContinuousLinearMap.smul_apply]

theorem momentum : (∫ v, f v • v) = 0 := by
  obtain ⟨c,hc⟩ := h.shape
  have he (v) : f (-v) = f v := by simp [hc,quad]
  have hh := integral_neg_eq_self (μ := volume) (fun v => f v • v)
  simp only [he,smul_neg,integral_neg] at hh
  ext i
  have hi := congrArg (fun x : Velocity => x i) hh
  simp only [PiLp.neg_apply] at hi
  simp only [PiLp.zero_apply]
  linarith only [hi]

theorem upper : ∃ L > (0:ℝ), ∀ v, f v ≤ L * exp (-‖v‖^2/L) := by
  obtain ⟨c,hc⟩ := h.shape
  obtain ⟨a,ha,hh⟩ := quad_decay h.negative
  let L := max (exp c) a⁻¹
  have hL : 0 < L := (exp_pos _).trans_le (le_max_left _ _)
  have he : L⁻¹ ≤ a := (inv_anti₀ (inv_pos.mpr ha) (le_max_right _ _)).trans_eq (inv_inv a)
  refine ⟨L,hL,fun v => ?_⟩
  rw [hc,add_comm,exp_add]
  refine mul_le_mul (le_max_left _ _) (exp_le_exp.mpr ((hh v).trans ?_)) (exp_pos _).le hL.le
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)]

theorem initial : ∃ b, InitialDensity b f := by
  obtain ⟨L,hL,hl⟩ := h.upper
  obtain ⟨c,hc⟩ := h.shape
  let J := ‖(2:ℝ) • A‖ + 1
  have hj : 0 < J := by unfold J; positivity
  have hd : Differentiable ℝ (logDensity f) := by
    rw [show logDensity f = fun v => quad A v + c from funext fun v => by
      rw [logDensity,hc,log_exp]]
    exact ((quad_smooth A).differentiable (by simp)).add_const _
  have hg : Differentiable ℝ (logGradient f) := by
    rw [h.linear]
    exact ContinuousLinearMap.differentiable _
  have hdata : ClassicalData L J J f := by
    refine ⟨⟨h.positive,h.mass,h.momentum,h.energy,hl,hd,fun v => ?_⟩,hg,fun v => ?_⟩
    · rw [h.linear]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (le_add_of_nonneg_right zero_le_one) (norm_le_bracket _) (norm_nonneg _) hj.le)
    rw [logHessian,h.linear,ContinuousLinearMap.fderiv]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right hj.le
      (one_le_pow₀ (bracket_ge_one v)))
  obtain ⟨b,_,_,_,hb⟩ := hdata.initial hL hj hj
  exact ⟨b,hb⟩

end Anisotropic
end FengWangKac.Sharp.Lower
