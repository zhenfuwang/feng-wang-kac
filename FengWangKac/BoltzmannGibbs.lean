import FengWangKac.BoltzmannEntropyCost
import Mathlib.MeasureTheory.Integral.Prod

/-! # The entropy inequality and integrability of nonnegative observables -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {u v X : α → ℝ} {s : ℝ}

structure Entropic (μ : Measure α) (u v : α → ℝ) : Prop where
  left : ∀ᵐ z ∂μ, 0 ≤ u z
  right : ∀ᵐ z ∂μ, 0 ≤ v z
  support : ∀ᵐ z ∂μ, 0 < u z → 0 < v z
  mass : (∫ z, u z ∂μ) = 1
  reference : (∫ z, v z ∂μ) = 1
  entropy : Integrable (fun z => u z * log (u z / v z)) μ

def expWeight (v X : α → ℝ) (s : ℝ) (z : α) := v z * exp (s * X z)

namespace Entropic

theorem partition_pos (h : Entropic μ u v) (he : Integrable (expWeight v X s) μ) :
    0 < ∫ z, expWeight v X s z ∂μ := by
  have hn : ∀ᵐ z ∂μ, 0 ≤ expWeight v X s z := h.right.mono fun _ hz =>
    mul_nonneg hz (exp_pos _).le
  by_contra! hh
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn he).mp
    (hh.antisymm (integral_nonneg_of_ae hn))
  have hv : v =ᵐ[μ] 0 := by
    filter_upwards [hz] with z he'
    exact (mul_eq_zero.mp he').resolve_right (exp_pos _).ne'
  exact one_ne_zero (h.reference.symm.trans ((integral_congr_ae hv).trans (integral_zero _ _)))

theorem majorant (h : Entropic μ u v) (he : Integrable (expWeight v X s) μ) :
    let Z := ∫ z, expWeight v X s z ∂μ
    ∃ g : α → ℝ, Integrable g μ ∧
      (∫ z, g z ∂μ) = (∫ z, u z * log (u z / v z) ∂μ) + log Z ∧
      ∀ᵐ z ∂μ, s * (u z * X z) ≤ g z := by
  intro Z
  have hZ : 0 < Z := h.partition_pos he
  let g := fun z => u z * log (u z / v z) + expWeight v X s z / Z + u z * (log Z - 1)
  have hi := h.entropy.add'' (he.div_const Z)
  have hj := (Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)).mul_const (log Z - 1)
  refine ⟨g,hi.add hj,?_,?_⟩
  · unfold g
    rw [integral_add hi hj,integral_add h.entropy (he.div_const Z),integral_div,
      integral_mul_const,h.mass,div_self hZ.ne']
    ring
  filter_upwards [h.left,h.right,h.support] with z hx hy hp
  rcases hx.eq_or_lt with hx|hx
  · simpa [g,← hx] using div_nonneg (show 0 ≤ expWeight v X s z from
      mul_nonneg hy (exp_pos _).le) hZ.le
  have hh := ell_young hx.le (hp hx) (s * X z - log Z)
  rw [Real.exp_sub,Real.exp_log hZ,ell] at hh
  unfold g expWeight
  rw [mul_sub (v z),← mul_div_assoc] at hh
  linarith only [hh]

theorem gibbs (h : Entropic μ u v) (hs : 0 < s) (he : Integrable (expWeight v X s) μ)
    (hi : Integrable (fun z => u z * X z) μ) :
    (∫ z, u z * X z ∂μ) ≤
      ((∫ z, u z * log (u z / v z) ∂μ) + log (∫ z, expWeight v X s z ∂μ)) / s := by
  obtain ⟨g,hg,hg',hm⟩ := h.majorant he
  rw [le_div_iff₀ hs,mul_comm,← integral_const_mul,← hg']
  exact integral_mono_ae (hi.const_mul _) hg hm

theorem nonnegative_test (h : Entropic μ u v) (hs : 0 < s)
    (he : Integrable (expWeight v X s) μ) (hm : AEMeasurable X μ) (hn : ∀ᵐ z ∂μ, 0 ≤ X z) :
    Integrable (fun z => u z * X z) μ ∧
    (∫ z, u z * X z ∂μ) ≤
      ((∫ z, u z * log (u z / v z) ∂μ) + log (∫ z, expWeight v X s z ∂μ)) / s := by
  obtain ⟨g,hg,_,hb⟩ := h.majorant he
  have hu := Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)
  have hi : Integrable (fun z => u z * X z) μ := by
    refine (hg.div_const s).mono' (hu.aemeasurable.mul hm).aestronglyMeasurable ?_
    filter_upwards [hb,h.left,hn] with z hz hx hy
    rw [Real.norm_of_nonneg (mul_nonneg hx hy),le_div_iff₀ hs,mul_comm]
    exact hz
  exact ⟨hi,h.gibbs hs he hi⟩

end Entropic
end FengWangKac.Boltzmann
