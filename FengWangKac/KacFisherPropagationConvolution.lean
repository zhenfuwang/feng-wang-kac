import FengWangKac.KacFisherPropagationExchange
import Mathlib.Analysis.Convolution

/-!
# Polynomial convolution on configuration space

For a polynomial kernel and compactly supported input the convolution
is a polynomial even though the kernel is unbounded at infinity.
Differentiation commutes with smoothing on the input side. A kernel
invariant under relabeling preserves exchangeability.
-/

noncomputable section
open MeasureTheory ContinuousLinearMap Finset
open scoped ContDiff Convolution

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {K F : Configuration N → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def smoothBy (K : Configuration N → ℝ) (F : Configuration N → E) (V : Configuration N) :=
  ∫ W, K W • F (V-W)

theorem smoothBy_derivative (hk : Continuous K) (hf : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (V : Configuration N) :
    fderiv ℝ (smoothBy K F) V = smoothBy K (fderiv ℝ F) V := by
  have h := (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    (hk.locallyIntegrable (μ := volume)) hf V).fderiv
  change fderiv ℝ (K ⋆[lsmul ℝ ℝ,volume] F) V = _
  rw [h,convolution_def,smoothBy]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  ext H
  rfl

private theorem haar_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure] : μ.IsNegInvariant := by infer_instance

local instance : (volume : Measure (Configuration N)).IsNegInvariant := haar_neg volume

theorem smoothBy_swap (K F : Configuration N → ℝ) (V : Configuration N) :
    smoothBy K F V = ∫ W, K (V-W) * F W := by
  change (K ⋆[lsmul ℝ ℝ,volume] F) V = _
  rw [convolution_lsmul_swap]
  rfl

theorem smoothBy_nonneg (hk : ∀ V, 0 ≤ K V) (hf : ∀ V, 0 ≤ F V) (V : Configuration N) :
    0 ≤ smoothBy K F V :=
  integral_nonneg fun _ => mul_nonneg (hk _) (hf _)

theorem smoothBy_symmetric (hk : Symmetric K) (hf : Symmetric F) :
    Symmetric (smoothBy K F) := by
  intro σ V
  have he := (relabel_measurePreserving σ).integral_comp (relabel σ).measurableEmbedding
    (fun W => K W • F (V ∘ σ - W))
  rw [smoothBy,← he]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  change K (W ∘ σ) • F ((V-W) ∘ σ) = _
  rw [hk,hf]

private inductive Separated : (Configuration N → Configuration N → ℝ) → Prop
  | tensor {p q : Configuration N → ℝ} (hp : p ∈ configurationAlgebra N) (hq : Continuous q) :
      Separated (fun V W => p V * q W)
  | add {A B : Configuration N → Configuration N → ℝ} (ha : Separated A) (hb : Separated B) :
      Separated (fun V W => A V W + B V W)

private theorem Separated.mul {A B : Configuration N → Configuration N → ℝ}
    (ha : Separated A) (hb : Separated B) : Separated (fun V W => A V W * B V W) := by
  induction ha with
  | @tensor p q hp hq =>
    induction hb with
    | @tensor r t hr ht =>
      simp_rw [mul_mul_mul_comm (p _) (q _) (r _) (t _)]
      exact tensor ((configurationAlgebra N).mul_mem hp hr) (hq.mul ht)
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact h₁.add h₂
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂

private theorem separated_shift (hk : K ∈ configurationAlgebra N) :
    Separated (fun V W => K (V-W)) := by
  induction hk using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨i,k⟩,rfl⟩ := hz
    have hp : (fun V : Configuration N => V i k) ∈ configurationAlgebra N :=
      Algebra.subset_adjoin (Set.mem_range_self (i,k))
    have ha := Separated.tensor hp (continuous_const (y := (1:ℝ)))
    have hb := Separated.tensor (configurationAlgebra N).one_mem
      (configuration_smooth hp).continuous.neg
    simpa [sub_eq_add_neg] using ha.add hb
  | algebraMap c =>
    simpa using Separated.tensor (N := N) (configurationAlgebra N).one_mem
      (continuous_const (y := c))
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

private theorem Separated.integrate {A : Configuration N → Configuration N → ℝ}
    (ha : Separated A) (hf : Continuous F) (hc : HasCompactSupport F) :
    (∀ V, Continuous (A V)) ∧
      (fun V => ∫ W, A V W * F W) ∈ configurationAlgebra N := by
  induction ha with
  | @tensor p q hp hq =>
    refine ⟨fun _ => continuous_const.mul hq,?_⟩
    simp_rw [mul_assoc,integral_const_mul]
    exact (configurationAlgebra N).mul_mem hp ((configurationAlgebra N).algebraMap_mem _)
  | @add A B _ _ h₁ h₂ =>
    have hi (V) := ((h₁.1 V).mul hf).integrable_of_hasCompactSupport (μ := volume) hc.mul_left
    have hj (V) := ((h₂.1 V).mul hf).integrable_of_hasCompactSupport (μ := volume) hc.mul_left
    refine ⟨fun V => (h₁.1 V).add (h₂.1 V),?_⟩
    simp_rw [add_mul,integral_add (hi _) (hj _)]
    exact (configurationAlgebra N).add_mem h₁.2 h₂.2

theorem smoothBy_polynomial (hk : K ∈ configurationAlgebra N)
    (hf : Continuous F) (hc : HasCompactSupport F) :
    smoothBy K F ∈ configurationAlgebra N := by
  rw [show smoothBy K F = _ from funext (smoothBy_swap K F)]
  exact ((separated_shift hk).integrate hf hc).2

end FengWangKac.KacFisherPropagation
