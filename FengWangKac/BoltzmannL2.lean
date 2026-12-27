import FengWangKac.BoltzmannJumpIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder

/-! # L² estimates for the pre- and post-collision evaluations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

abbrev Space {α : Type*} [MeasurableSpace α] (μ : Measure α) := Lp ℝ 2 μ

variable {f g : Space μ}

theorem norm_square (f : Space μ) : ‖f‖^2 = ∫ x, f x^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial,sq]

theorem pairing (f g : Space μ) : ⟪f,g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial,mul_comm]

namespace Jump

variable {J : Jump μ} {L : ℝ}

private theorem lift_mem {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {f : α → ℝ} (hf : MemLp f 2 μ) (T : β → α)
    (hm : AEStronglyMeasurable (fun z => f (T z)) ν)
    (hi : ∀ g : α → ℝ, Integrable g μ → Integrable (fun z => g (T z)) ν) :
    MemLp (fun z => f (T z)) 2 ν := by
  apply (memLp_two_iff_integrable_sq hm).mpr
  exact hi (fun a => f a ^ 2) hf.integrable_sq

theorem Bounded.source_L2 (h : J.Bounded L) {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun z => f z.1) 2 J.law :=
  lift_mem hf Prod.fst (J.source_meas hf.aestronglyMeasurable)
    (fun _ h' => h.source h')

theorem Bounded.target_L2 (h : J.Bounded L) {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun z => f (J.target z)) 2 J.law :=
  lift_mem hf J.target (J.target_meas hf.aestronglyMeasurable)
    (fun _ h' => h.target h')

theorem Bounded.move_L2 (h : J.Bounded L) (f : Space μ) : MemLp (J.move f) 2 J.law :=
  (h.target_L2 (Lp.memLp f)).sub (h.source_L2 (Lp.memLp f))

theorem Bounded.move_bound [SFinite μ] (h : J.Bounded L) (f : Space μ) :
    (∫ z, J.move f z ^ 2 ∂J.law) ≤ 4 * L * ‖f‖^2 := by
  have hi := (Lp.memLp f).integrable_sq
  have ha := h.target hi
  have hb := h.source hi
  have hv := integral_mono (h.move_L2 f).integrable_sq ((ha.add'' hb).const_mul 2)
    (fun z => show J.move f z ^ 2 ≤ 2 * (f (J.target z)^2 + f z.1^2) by
      unfold Jump.move
      nlinarith only [sq_nonneg (f (J.target z) + f z.1)])
  rw [integral_const_mul,integral_add ha hb,h.target_integral hi,h.source_integral hi] at hv
  have hh := integral_mono (hi.bdd_mul J.frequency_meas.aestronglyMeasurable
    ⟨L,fun a => (Real.norm_of_nonneg (J.frequency_nonneg a)).trans_le (h.bound a)⟩)
    (hi.const_mul L) (fun a => mul_le_mul_of_nonneg_right (h.bound a) (sq_nonneg (f a)))
  rw [integral_const_mul,← norm_square] at hh
  linarith only [hv,hh]

end Jump
end FengWangKac.Boltzmann
