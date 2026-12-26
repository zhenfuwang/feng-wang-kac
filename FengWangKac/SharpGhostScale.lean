import FengWangKac.SharpGhostSample

/-!
# Integrating the auxiliary comparison cost

A weight on the first sample contributes once under the likelihood and
once under the original law.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}

variable [IsProbabilityMeasure μ] {H W : α → ℝ}

theorem scale_integral (hi : Integrable H μ) (hm : (∫ x, H x ∂μ) = 1)
    (hw : Integrable W μ) (hh : Integrable (fun x => H x * W x) μ) (c : ℝ) :
    Integrable (fun z : α × α => (H z.1 + 1 + c) * (W z.1 + W z.2)) (μ.prod μ) ∧
    (∫ z, (H z.1 + 1 + c) * (W z.1 + W z.2) ∂μ.prod μ) =
      (∫ x, H x * W x ∂μ) + (3 + 2*c) * ∫ x, W x ∂μ := by
  let A := fun x => H x + 1 + c
  have ha : Integrable A μ := (hi.add'' (integrable_const _)).add'' (integrable_const _)
  have ha' : Integrable (fun x => A x * W x) μ := by
    unfold A
    simp_rw [add_mul,one_mul]
    exact (hh.add'' hw).add'' (hw.const_mul _)
  have h₁ : (∫ x, A x ∂μ) = 2 + c := by
    unfold A
    rw [integral_add (hi.add'' (integrable_const _)) (integrable_const _),
      integral_add hi (integrable_const _),integral_const,integral_const,hm]
    simp only [measureReal_univ_eq_one,one_smul]
    ring
  have h₂ : (∫ x, A x * W x ∂μ) = (∫ x, H x * W x ∂μ) + (1+c) * ∫ x, W x ∂μ := by
    unfold A
    simp_rw [add_mul,one_mul]
    rw [integral_add (hh.add'' hw) (hw.const_mul _),integral_add hh hw,integral_const_mul]
    ring
  have hL : Integrable (fun z : α × α => A z.1 * W z.1) (μ.prod μ) :=
    (measurePreserving_fst (ν := μ)).integrable_comp_of_integrable ha'
  have hR := ha.mul_prod hw
  change Integrable (fun z : α × α => A z.1 * (W z.1 + W z.2)) (μ.prod μ) ∧
    (∫ z, A z.1 * (W z.1 + W z.2) ∂μ.prod μ) = _
  simp_rw [mul_add (A _)]
  rw [integral_add hL hR,integral_fun_fst (fun x => A x * W x),integral_prod_mul,h₁,h₂]
  simp only [measureReal_univ_eq_one,one_smul]
  exact ⟨hL.add'' hR,by ring⟩

end FengWangKac.Sharp.Ghost
