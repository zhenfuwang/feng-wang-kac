import FengWangKac.SharpLabelsCoordinates
import FengWangKac.SharpGroupPermutation
import FengWangKac.SharpGroupRows

/-! # Testing any ordered block and any two distinct coordinates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}

theorem marginal_test (hf : PositiveDensity f) (h : EntropyPair F (tensorDensity f))
    (he : ExchangeableDensity F) (hk : k ≤ n) (e : Fin k ↪ Fin n)
    {g : Configuration k → ℝ} (hg : Measurable g) :
    (Integrable (fun V => F V * g (V ∘ e)) ↔ Integrable (fun v => marginalDensity hk F v * g v)) ∧
    (∫ V, F V * g (V ∘ e)) = ∫ v, marginalDensity hk F v * g v := by
  have ht := h.marginal hf hk
  let E := fun V : Configuration n => V ∘ e
  have hE : Measurable E := measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  refine weighted_observable h.integrable_left h.nonneg ht.integrable_left ht.nonneg
    (weighted_map h.integrable_left h.nonneg ht.integrable_left ht.nonneg hE ?_) hg
  intro ψ hψ
  have hx := ratio_marginal he h hf hk e ψ hψ
  rwa [ratio_integral hf (fun V => ψ (V ∘ e)),ratio_integral hf ψ] at hx

theorem pair_projection (μ : Measure Velocity) [IsProbabilityMeasure μ]
    {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun V => (V i,V j)) (law μ n) (μ.prod μ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) i
    have hk := measurePreserving_eval (fun _ : Fin m => μ) k
    exact ((MeasurePreserving.id μ).prod hk).comp he

theorem product_test {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {e : Configuration n → α} {g : α → ℝ} (hf : PositiveDensity f)
    (hp : MeasurePreserving e (law (hf.law : Measure Velocity) n) μ) (hg : Measurable g) :
    (Integrable (fun V => tensorDensity f V * g (e V)) ↔ Integrable g μ) ∧
      (∫ V, tensorDensity f V * g (e V)) = ∫ x, g x ∂μ := by
  have he : law (hf.law : Measure Velocity) n = weighted volume (tensorDensity f) :=
    (hf.tensor_law n).symm
  have hi := tensorDensity_integrable (N := n) hf.integrable
  have hn := ae_of_all volume fun V : Configuration n => (tensorDensity_pos hf.pos V).le
  constructor
  · rw [← integrable_weighted hi hn,← he]
    exact hp.integrable_comp hg.aestronglyMeasurable
  rw [← integral_weighted hi hn,← he,← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable).symm

theorem relabel_test (h : ExchangeableDensity F) (σ : Equiv.Perm (Fin n))
    (X : Configuration n → ℝ) :
    (∫ V, F V * X (V ∘ σ)) = ∫ V, F V * X V := by
  have hp := volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl Velocity)
    (MeasurePreserving.id volume)
  refine Eq.trans ?_ (hp.integral_comp' (fun V => F V * X V))
  apply integral_congr_ae
  filter_upwards [h σ] with V hv
  exact congrArg (· * X (V ∘ σ)) hv.symm

end FengWangKac.Sharp.Lower
