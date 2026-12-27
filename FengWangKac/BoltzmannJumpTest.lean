import FengWangKac.BoltzmannJumpIntegral

/-! # Moving the jump generator between a density and a test -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace Jump

variable {J : Jump μ} {L C : ℝ} {f g : α → ℝ} {H : α × Direction → ℝ}

theorem reverse_integral (J : Jump μ) (H : α → α → ℝ) :
    (∫ x, H (J.target x) x.1 ∂J.law) = ∫ x, H x.1 (J.target x) ∂J.law := by
  have he := J.balanced.integral_comp' (fun x => H x.1 (J.target x))
  simp only [J.target_flip] at he
  exact he

theorem Bounded.test_source (hb : J.Bounded L) (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hc : ∀ a, ‖g a‖ ≤ C) :
    Integrable (fun x => g x.1 * f x.1) J.law :=
  (hb.source hf).bdd_mul (J.source_meas hg) ⟨C,fun _ => hc _⟩

theorem Bounded.test_target (hb : J.Bounded L) (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hc : ∀ a, ‖g a‖ ≤ C) :
    Integrable (fun x => g (J.target x) * f x.1) J.law :=
  (hb.source hf).bdd_mul (J.target_meas hg) ⟨C,fun _ => hc _⟩

theorem Bounded.test_move (hb : J.Bounded L) (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hc : ∀ a, ‖g a‖ ≤ C) :
    Integrable (fun x => J.move g x * f x.1) J.law := by
  simp only [Jump.move,sub_mul]
  exact (hb.test_target hf hg hc).sub (hb.test_source hf hg hc)

variable [SFinite μ]

theorem test_generator (hi : Integrable (fun x => g x.1 * J.move f x) J.law) :
    (∫ a, g a * J.generator f a ∂μ) = ∫ x, g x.1 * J.move f x ∂J.law := by
  rw [disintegrate hi]
  simp_rw [generator,mul_left_comm (J.rate _) (g _) _,integral_const_mul]

theorem Bounded.test (hb : J.Bounded L) (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hc : ∀ a, ‖g a‖ ≤ C) :
    (∫ a, g a * J.generator f a ∂μ) = ∫ x, J.move g x * f x.1 ∂J.law := by
  have hi := (hb.move hf).bdd_mul (J.source_meas hg) ⟨C,fun _ => hc _⟩
  have hj := (hb.target hf).bdd_mul (J.source_meas hg) ⟨C,fun _ => hc _⟩
  have he := J.reverse_integral (fun a b => g b * f a)
  rw [test_generator hi]
  simp only [Jump.move,mul_sub,sub_mul]
  rw [integral_sub hj (hb.test_source hf hg hc),
    integral_sub (hb.test_target hf hg hc) (hb.test_source hf hg hc),he]

theorem Bounded.symmetric (hb : J.Bounded L) (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hc : ∀ a, ‖g a‖ ≤ C) :
    (∫ a, g a * J.generator f a ∂μ) = ∫ a, f a * J.generator g a ∂μ := by
  have hi : Integrable (fun x => f x.1 * J.move g x) J.law := by
    simpa only [mul_comm] using hb.test_move hf hg hc
  rw [hb.test hf hg hc,test_generator hi]
  simp only [mul_comm]

end Jump
end FengWangKac.Boltzmann
