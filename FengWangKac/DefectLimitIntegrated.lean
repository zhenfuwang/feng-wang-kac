import FengWangKac.DefectLimitPair
import FengWangKac.DefectLimitMean

/-! # Stability of the integrated mean-field defect on low-energy laws -/

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology InnerProductSpace

namespace FengWangKac.DefectLimit

variable {f : Velocity → ℝ} {g : ℕ → Velocity → ℝ} {G H G' H' K B b D d : ℝ}
  {N : ℕ} {F : Configuration N → ℝ} {A : Configuration N → Configuration N}

theorem mean_measurable (hf : FluxBounds f G H) (hw : FluxWeight f B b) :
    Measurable (meanDefect f) := by
  have hd : Differentiable ℝ (meanFlux f) := hf.weightedFlux_diff hw
  have hm : Measurable (velocityDivergence (meanFlux f)) := by
    rw [show velocityDivergence (meanFlux f) = FisherPair.trace ∘ fderiv ℝ (meanFlux f) from
      funext fun v => FisherPair.divergence_trace (hd v)]
    exact FisherPair.trace.continuous.measurable.comp (measurable_fderiv _ _)
  exact hm.add (hd.continuous.inner (𝕜 := ℝ) hf.diff.continuous).measurable

theorem mean_bound (hs : Function.support F ⊆ lowEnergy K N) (hf : FluxBounds f G H)
    (hw : FluxWeight f B b) (i : Fin N) (V : Configuration N) :
    ‖meanDefect f (V i) * F V‖ ≤ |meanDefectScale G H B b| * (K*N) * ‖F V‖ := by
  by_cases hz : F V = 0
  · simp [hz]
  rw [norm_mul,Real.norm_eq_abs (meanDefect _ _)]
  refine mul_le_mul_of_nonneg_right ((hf.meanDefect_bound hw _).trans ?_) (norm_nonneg _)
  exact mul_le_mul (le_abs_self _) (bracket_bound (hs hz) i) (sq_nonneg _) (abs_nonneg _)

theorem mean_integrable (hs : Function.support F ⊆ lowEnergy K N) (hi : Integrable F)
    (hf : FluxBounds f G H) (hw : FluxWeight f B b) (i : Fin N) :
    Integrable (fun V => meanDefect f (V i) * F V) :=
  (hi.norm.const_mul _).mono'
    (((mean_measurable hf hw).comp (measurable_pi_apply i)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (ae_of_all _ (mean_bound hs hf hw i))

def pairSum (f : Velocity → ℝ) (F : Configuration N → ℝ) :=
  ∑ i, ∑ j ∈ Ioi i, ((∫ V, directedDefect f (V i) (V j) * F V) +
    ∫ V, directedDefect f (V j) (V i) * F V)

theorem integral_formula (ha : HasWeakScore F A) (hi : Integrable F) (hn : 0 ≤ᵐ[volume] F)
    (hs : Function.support F ⊆ lowEnergy K N) (hf : FluxBounds f G H)
    (hw : FluxWeight f B b) :
    Integrable (fun V => meanFieldDefect f V * F V) ∧
    integratedDefect f F = pairSum f F / (N:ℝ)^2 -
      (∑ i, ∫ V, meanDefect f (V i) * F V) / N := by
  have hp := ha.relative hi hs hf.diff.continuous
  have hd (i j : Fin N) (hne : i ≠ j) := hp.integrable_directed hi hn hs hf hne
  have hpair (i j : Fin N) (hj : j ∈ Ioi i) :
      Integrable (fun V => directedDefect f (V i) (V j) * F V +
        directedDefect f (V j) (V i) * F V) :=
    (hd i j (mem_Ioi.mp hj).ne).add (hd j i (mem_Ioi.mp hj).ne')
  have hsum (i : Fin N) := integrable_finset_sum _ (hpair i)
  have hm := mean_integrable hs hi hf hw
  have he (V : Configuration N) :
      meanFieldDefect f V * F V =
        (∑ i, ∑ j ∈ Ioi i, (directedDefect f (V i) (V j) * F V +
          directedDefect f (V j) (V i) * F V)) / (N:ℝ)^2 -
          (∑ i, meanDefect f (V i) * F V) / N := by
    simp only [meanFieldDefect,sub_mul,div_mul_eq_mul_div,sum_mul,pairDefect,add_mul]
  have hx := (integrable_finset_sum univ (fun i _ => hsum i)).div_const ((N:ℝ)^2)
  have hy := (integrable_finset_sum univ (fun i _ => hm i)).div_const (N:ℝ)
  unfold integratedDefect pairSum
  simp_rw [he]
  refine ⟨hx.sub hy,?_⟩
  rw [integral_sub hx hy,integral_div,integral_div,integral_finset_sum _ (fun i _ => hsum i),
    integral_finset_sum _ (fun i _ => hm i)]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (hpair i)]
  exact sum_congr rfl fun j hj =>
    integral_add (hd i j (mem_Ioi.mp hj).ne) (hd j i (mem_Ioi.mp hj).ne')

theorem integrated (ha : HasWeakScore F A) (hi : Integrable F) (hn : 0 ≤ᵐ[volume] F)
    (hs : Function.support F ⊆ lowEnergy K N) (hf : FluxBounds f G H) (hw : FluxWeight f B b)
    (hg : ∀ n, FluxBounds (g n) G' H') (hg' : ∀ n, FluxWeight (g n) D d)
    (h₀ : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (h₁ : ∀ x, Tendsto (fun n => logGradient (g n) x) atTop (𝓝 (logGradient f x)))
    (h₂ : ∀ x, Tendsto (fun n => logHessian (g n) x) atTop (𝓝 (logHessian f x))) :
    Tendsto (fun n => integratedDefect (g n) F) atTop (𝓝 (integratedDefect f F)) := by
  have hpair : Tendsto (fun n => pairSum (g n) F) atTop (𝓝 (pairSum f F)) := by
    unfold pairSum
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j hj => ?_
    have hij := (mem_Ioi.mp hj).ne
    exact (pair_integral ha hi hn hs hf hg h₁ h₂ hij).add
      (pair_integral ha hi hn hs hf hg h₁ h₂ hij.symm)
  have havg (i : Fin N) : Tendsto (fun n => ∫ V, meanDefect (g n) (V i) * F V)
      atTop (𝓝 (∫ V, meanDefect f (V i) * F V)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (mean_integrable hs hi (hg n) (hg' n) i).1)
      (hi.norm.const_mul (|meanDefectScale G' H' D d| * (K*N)))
      (fun n => ae_of_all _ (mean_bound hs (hg n) (hg' n) i)) ?_
    exact ae_of_all _ fun V => (mean hf hw hg hg' h₀ h₁ h₂ (V i)).mul_const _
  have he (n) := (integral_formula ha hi hn hs (hg n) (hg' n)).2
  simp_rw [he,(integral_formula ha hi hn hs hf hw).2]
  exact (hpair.div_const _).sub ((tendsto_finset_sum _ fun i _ => havg i).div_const _)

end FengWangKac.DefectLimit
