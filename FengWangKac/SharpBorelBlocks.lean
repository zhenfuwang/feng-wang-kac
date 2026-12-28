import FengWangKac.SharpProductTransport
import Mathlib.MeasureTheory.Integral.Prod

/-! # Block likelihoods and their entropies on a general base space -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

def splitIndex (hk : k ≤ n) : Fin k ⊕ Fin (n-k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

def append (hk : k ≤ n) (x : Block E k) (y : Block E (n-k)) : Block E n :=
  Sum.elim x y ∘ (splitIndex hk).symm

theorem append_measurable (hk : k ≤ n) :
    Measurable (fun z : Block E k × Block E (n-k) => append hk z.1 z.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  simp only [append,Function.comp_apply]
  cases (splitIndex hk).symm i with
  | inl j => exact (measurable_pi_apply j).comp measurable_fst
  | inr j => exact (measurable_pi_apply j).comp measurable_snd

omit [MeasurableSpace E] [MeasurableSpace G] in
theorem sample_append (hk : k ≤ n) (x : Block E k) (y : Block E (n-k)) (g : E → G) :
    sample g n (append hk x y) = append hk (sample g k x) (sample g (n-k) y) := by
  funext i
  simp only [sample,append,Function.comp_apply]
  cases (splitIndex hk).symm i <;> rfl

def marginal (μ : Measure E) (hk : k ≤ n) (R : Block E n → ℝ) (x : Block E k) : ℝ :=
  ∫ y, R (append hk x y) ∂iid μ (n-k)

def entropy (μ : Measure E) (hk : k ≤ n) (R : Block E n → ℝ) : ℝ :=
  ∫ x, marginal μ hk R x * Real.log (marginal μ hk R x) ∂iid μ k

theorem marginal_measurable [IsProbabilityMeasure μ] {R : Block E n → ℝ}
    (hR : Measurable R) (hk : k ≤ n) : Measurable (marginal μ hk R) :=
  ((hR.comp (append_measurable hk)).stronglyMeasurable.integral_prod_right'
    (ν := iid μ (n-k))).measurable

end FengWangKac.Sharp.Borel
