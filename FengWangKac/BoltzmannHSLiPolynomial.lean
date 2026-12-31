import FengWangKac.BoltzmannHSLiForm
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Gaussian weights on polynomial radial profiles -/

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.GaussianMode

variable {f g h x z : ℝ → ℝ} {a b c d k m p r s γ ℓ : ℝ}


/-- Polynomial functions as a convenient class of radial tests. -/
def Poly (f : ℝ → ℝ) := ∃ P : Polynomial ℝ, f = fun r => P.eval r

theorem Poly.const (a : ℝ) : Poly (fun _ => a) :=
  ⟨Polynomial.C a, by simp⟩

theorem Poly.var : Poly (fun r => r) := ⟨Polynomial.X, by simp⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun r => f r + g r) := by
  obtain ⟨P, rfl⟩ := hf
  obtain ⟨Q, rfl⟩ := hg
  exact ⟨P + Q, by simp⟩

theorem Poly.sub (hf : Poly f) (hg : Poly g) : Poly (fun r => f r - g r) := by
  obtain ⟨P, rfl⟩ := hf
  obtain ⟨Q, rfl⟩ := hg
  exact ⟨P - Q, by simp⟩

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun r => f r * g r) := by
  obtain ⟨P, rfl⟩ := hf
  obtain ⟨Q, rfl⟩ := hg
  exact ⟨P * Q, by simp⟩

theorem Poly.pow (hf : Poly f) (n : ℕ) : Poly (fun r => f r ^ n) := by
  obtain ⟨P, rfl⟩ := hf
  exact ⟨P ^ n, by simp⟩

theorem Poly.next (hf : Poly f) : Poly (deriv f) := by
  obtain ⟨P, rfl⟩ := hf
  exact ⟨P.derivative, funext (fun _ => P.deriv)⟩

theorem Poly.smooth_all (hf : Poly f) : ContDiff ℝ ∞ f := by
  obtain ⟨P, rfl⟩ := hf
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

theorem Poly.smooth (hf : Poly f) : Smooth f := hf.smooth_all.contDiffOn

def envelope (s : ℝ) (f : ℝ → ℝ) (r : ℝ) := r ^ s * exp (-(r ^ 2) / 2) * f r

theorem Poly.integrable (hf : Poly f) (hs : -1 < s) :
    IntegrableOn (envelope s f) (Ioi 0) := by
  obtain ⟨P, rfl⟩ := hf
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    apply IntegrableOn.congr_fun (hP.add hQ) _ measurableSet_Ioi
    intro r _
    simp [envelope, mul_add]
  | monomial n a =>
    have hsn : -1 < s + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hI := integrableOn_rpow_mul_exp_neg_mul_sq (show 0 < (1 / 2 : ℝ) by norm_num) hsn
    apply IntegrableOn.congr_fun (hI.mul_const a) _ measurableSet_Ioi
    intro r hr
    dsimp only
    rw [Real.rpow_add hr, Real.rpow_natCast]
    simp only [envelope, Polynomial.eval_monomial]
    rw [show -(1 / 2 : ℝ) * r ^ 2 = -(r ^ 2) / 2 by ring]
    ac_rfl

theorem Poly.tendsto_zero (hf : Poly f) (hs : 0 < s) :
    Tendsto (envelope s f) (𝓝[>] 0) (𝓝 0) := by
  have h1 := Real.continuousAt_rpow_const 0 s (Or.inr hs.le)
  have h2 : ContinuousAt (fun r : ℝ => exp (-(r ^ 2) / 2)) 0 := by fun_prop
  have h3 : ContinuousAt (envelope s f) 0 :=
    (h1.mul h2).mul hf.smooth_all.continuous.continuousAt
  have hz : envelope s f 0 = 0 := by simp [envelope, Real.zero_rpow hs.ne']
  have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [hz] at h4

theorem Poly.tendsto_top (hf : Poly f) (s : ℝ) :
    Tendsto (envelope s f) atTop (𝓝 0) := by
  obtain ⟨P, rfl⟩ := hf
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have h := hP.add hQ
    rw [zero_add] at h
    apply h.congr'
    exact Eventually.of_forall (fun _ => by simp [envelope, mul_add])
  | monomial n a =>
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((s + n) / 2)
      (1 / 2) (by norm_num)).comp
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num))).mul_const a
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Function.comp_apply, envelope, Polynomial.eval_monomial]
    rw [← Real.rpow_natCast_mul hr.le,
      show (↑(2 : ℕ) : ℝ) * ((s + ↑n) / 2) = s + ↑n by push_cast; ring,
      Real.rpow_add hr, Real.rpow_natCast]
    rw [show -(1 / 2 : ℝ) * r ^ 2 = -(r ^ 2) / 2 by ring]
    ac_rfl

end Fisher.GaussianMode
end FengWangKac.Boltzmann
