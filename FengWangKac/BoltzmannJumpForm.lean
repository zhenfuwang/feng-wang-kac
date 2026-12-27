import FengWangKac.BoltzmannDifference
import FengWangKac.BoltzmannForm
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The reversible Dirichlet form and its integral representations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}


namespace Jump.Bounded

variable {J : Jump μ} {L : ℝ} [SFinite μ]

def form (hb : J.Bounded L) : Form (Space μ) where
  op := (1/2 : ℝ) • hb.difference.adjoint.comp hb.difference
  symm x y := by
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      real_inner_smul_left,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  pos x := by
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
    positivity

theorem form_pairing (hb : J.Bounded L) (f g : Space μ) :
    ⟪hb.form.op f,g⟫_ℝ = 1/2 * ∫ z, J.move f z * J.move g z ∂J.law := by
  simp only [form,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,pairing]
  congr 1
  exact integral_congr_ae ((hb.difference_ae f).mul (hb.difference_ae g))

theorem form_energy (hb : J.Bounded L) (f : Space μ) :
    hb.form.energy f = 1/2 * ∫ z, J.move f z ^ 2 ∂J.law := by
  rw [Form.energy,hb.form_pairing]
  simp only [sq]

theorem form_mono {K : Jump μ} {M : ℝ} (hb : J.Bounded L) (hc : K.Bounded M)
    (ht : J.target = K.target) (hr : ∀ z, J.rate z ≤ K.rate z) (f : Space μ) :
    hb.form.energy f ≤ hc.form.energy f := by
  rw [hb.form_energy,hc.form_energy,J.law_integral,K.law_integral]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (J.law_integrable.mp (hb.move_L2 f).integrable_sq)
    (K.law_integrable.mp (hc.move_L2 f).integrable_sq) fun z => ?_) (by norm_num)
  unfold Jump.move
  rw [ht]
  exact mul_le_mul_of_nonneg_right (hr z) (sq_nonneg _)

theorem form_abs (hb : J.Bounded L) (f : Space μ) :
    hb.form.energy |f| ≤ hb.form.energy f := by
  rw [hb.form_energy,hb.form_energy]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae
    (hb.move_L2 |f|).integrable_sq (hb.move_L2 f).integrable_sq ?_) (by norm_num)
  filter_upwards [J.ae_first (Lp.coeFn_abs f),J.ae_target (Lp.coeFn_abs f)] with z hs ht
  simp only [Jump.move,ht,hs]
  exact sq_le_sq.mpr (abs_abs_sub_abs_le _ _)

end Jump.Bounded
end FengWangKac.Boltzmann
