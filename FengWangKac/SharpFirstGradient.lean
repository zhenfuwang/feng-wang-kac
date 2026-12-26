import FengWangKac.SharpFirstScalar
import FengWangKac.HigherQuotient
import FengWangKac.Defect

/-! # The two gradients of the shifted entropy tests -/

noncomputable section
open Real
open scoped ContDiff
namespace FengWangKac.Sharp.First

variable {g f : Velocity → ℝ}

def phi (g f : Velocity → ℝ) := logGradient (g+f) - logGradient f
def psi (g f : Velocity → ℝ) (v : Velocity) := slope (g v) (f v)
def theta (g f : Velocity → ℝ) (v : Velocity) := offset (g v) (f v)

theorem psi_eq (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) :
    psi g f = fun v => logDensity (g+f) v - logDensity f v - log 2 := by
  funext v
  have h := add_pos_of_nonneg_of_pos (hg v) (hf v)
  rw [psi,slope,log_div h.ne' (mul_pos zero_lt_two (hf v)).ne',
    log_mul (by norm_num) (hf v).ne',logDensity,logDensity,Pi.add_apply]
  ring

theorem psi_smooth (hs : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ f)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) : ContDiff ℝ ∞ (psi g f) := by
  rw [psi_eq hg hf]
  exact (((hs.add ht).log (fun v => (add_pos_of_nonneg_of_pos (hg v) (hf v)).ne')).sub
    (ht.log (fun v => (hf v).ne'))).sub contDiff_const

theorem theta_smooth (hs : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ f)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) : ContDiff ℝ ∞ (theta g f) :=
  ((psi_smooth hs ht hg hf).add contDiff_const).sub (hs.div ht (fun v => (hf v).ne'))

theorem gradient_psi (hs : Differentiable ℝ g) (ht : Differentiable ℝ f)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) : gradient (psi g f) = phi g f := by
  have ha : Differentiable ℝ (logDensity (g+f)) :=
    (hs.add ht).log fun v => (add_pos_of_nonneg_of_pos (hg v) (hf v)).ne'
  have hb : Differentiable ℝ (logDensity f) := ht.log fun v => (hf v).ne'
  funext v
  rw [psi_eq hg hf,gradient,fderiv_sub_const,fderiv_fun_sub (ha v) (hb v),map_sub]
  rfl

theorem gradient_ratio (hs : Differentiable ℝ g) (ht : Differentiable ℝ f)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) (v : Velocity) :
    gradient (fun w => g w / f w) v = (1 + g v / f v) • phi g f v := by
  have ha : Differentiable ℝ (g+f) := hs.add ht
  have hb (w) : 0 < (g+f) w := add_pos_of_nonneg_of_pos (hg w) (hf w)
  have he : (fun w => (g+f) w / f w) = fun w => g w / f w + 1 := by
    funext w
    rw [Pi.add_apply,add_div,div_self (hf w).ne']
  have hu := higherTheta_eq ht ha hf v
  rw [he,higherTheta,gradient_eq_density_smul_logGradient ha hb,← smul_sub] at hu
  have hd : gradient (fun w => g w / f w + 1) v = gradient (fun w => g w / f w) v := by
    rw [gradient,gradient,fderiv_add_const]
  rw [hd] at hu
  rw [← inv_smul_smul₀ (hf v).ne' (gradient (fun w => g w / f w) v),← hu,smul_smul]
  have hv : (f v)⁻¹ * (g+f) v = 1 + g v / f v := by
    rw [Pi.add_apply,mul_add,inv_mul_cancel₀ (hf v).ne',add_comm,div_eq_mul_inv,mul_comm (g v)]
  rw [hv]
  rfl

theorem gradient_theta (hs : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ f)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) (v : Velocity) :
    gradient (theta g f) v = -(g v / f v) • phi g f v := by
  have ha := hs.differentiable (by simp)
  have hb := ht.differentiable (by simp)
  have hd := ((psi_smooth hs ht hg hf).add (contDiff_const (c := (1:ℝ)))).differentiable
    (by simp)
  have hr := (hs.div ht (fun w => (hf w).ne')).differentiable (by simp)
  have he : gradient (theta g f) v =
      gradient (psi g f) v - gradient (fun w => g w / f w) v := by
    change gradient (fun w => psi g f w + 1 - g w / f w) v = _
    rw [gradient,fderiv_fun_sub (hd v) (hr v),map_sub,fderiv_add_const]
    rfl
  rw [he,gradient_psi ha hb hg hf,gradient_ratio ha hb hg hf,add_smul,one_smul,neg_smul]
  abel

end FengWangKac.Sharp.First
