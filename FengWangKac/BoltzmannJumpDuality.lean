import FengWangKac.BoltzmannJumpForm
import FengWangKac.BoltzmannJumpTest

/-! # Identification of the Hilbert space generator by testing against L² functions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}


namespace Jump.Bounded

variable {J : Jump μ} {L : ℝ}

variable {f g : α → ℝ}

theorem integrable_test (hb : J.Bounded L) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun a => g a * J.generator f a) μ := by
  have hi : Integrable (fun x => g x.1 * J.move f x) J.law :=
    (hb.source_L2 hg).integrable_mul ((hb.target_L2 hf).sub (hb.source_L2 hf))
  have he := (J.law_integrable.mp hi).integral_prod_left
  simp_rw [mul_left_comm (J.rate _) (g _) _,integral_const_mul] at he
  exact he

theorem duality [SFinite μ] (hb : J.Bounded L) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hb.form.op (hf.toLp f),hg.toLp g⟫_ℝ = -(∫ a, g a * J.generator f a ∂μ) := by
  have hi : Integrable (fun x => g x.1 * J.move f x) J.law :=
    (hb.source_L2 hg).integrable_mul ((hb.target_L2 hf).sub (hb.source_L2 hf))
  have hj : Integrable (fun x => g (J.target x) * J.move f x) J.law :=
    (hb.target_L2 hg).integrable_mul ((hb.target_L2 hf).sub (hb.source_L2 hf))
  have he := J.balanced.integral_comp' (fun x => g x.1 * J.move f x)
  simp only [J.move_flip,mul_neg,integral_neg] at he
  have ha : (∫ x, J.move (hf.toLp f) x * J.move (hg.toLp g) x ∂J.law) =
      ∫ x, g (J.target x) * J.move f x - g x.1 * J.move f x ∂J.law := by
    apply integral_congr_ae
    filter_upwards [J.ae_target hg.coeFn_toLp,J.ae_first hg.coeFn_toLp,
      J.ae_target hf.coeFn_toLp,J.ae_first hf.coeFn_toLp] with x ht hs ht' hs'
    simp only [Jump.move,ht,hs,ht',hs']
    ring
  rw [hb.form_pairing,ha,integral_sub hj hi,test_generator hi]
  change -(∫ x, g (J.target x) * J.move f x ∂J.law) =
    ∫ x, g x.1 * J.move f x ∂J.law at he
  linarith only [he]

end Jump.Bounded
end FengWangKac.Boltzmann
