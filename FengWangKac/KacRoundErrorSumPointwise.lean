import FengWangKac.KacRoundError
import FengWangKac.KacRoundErrorSumBasic

/-!
# Finite sums of angular errors

All pairwise estimates can be imposed on a single set of full measure.
A bounded density supplies a common majorant on the observation set
for every sufficiently fine scale.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace FengWangKac

variable {N : ℕ} {K L : Set (Configuration N)} {F : Configuration N → ℝ}

theorem angularError_measurable (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hi : Integrable F) {i j : Fin N} (hij : i ≠ j) (k : Fin 3) (n : ℕ) :
    Measurable (angularError L F i j k n) := by
  have hg := KacRoundError.integrable_indicator hL hs hij hi
  have hm : Measurable (fun V : Configuration N => ‖V i - V j‖⁻¹ ^ 3) := by fun_prop
  exact (contDiff_angular (roundMollify_smooth hg.locallyIntegrable n) i j k).continuous.measurable.sub
    (hm.mul (contDiff_angular (roundMollify_smooth hi.locallyIntegrable n) i j k).continuous.measurable)

theorem angularErrorSum_measurable (hK : IsCompact K) (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W) (hi : Integrable F) (n : ℕ) :
    Measurable (angularErrorSum K L n F) := by
  unfold angularErrorSum
  refine Measurable.indicator (Measurable.div_const (Measurable.div_const ?_ _) _) hK.measurableSet
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j hj =>
    Finset.measurable_sum _ fun k _ => ?_
  exact (angularError_measurable hL hs hi (Finset.mem_Ioi.mp hj).ne k n).pow_const 2

theorem angularErrorSum_ae_tendsto (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ V ∈ K, ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    (hi : Integrable F) :
    ∀ᵐ V ∂volume, Tendsto (fun n => angularErrorSum K L n F V) atTop (𝓝 0) := by
  have he : ∀ᵐ V ∂volume, ∀ i j : Fin N, ∀ k : Fin 3, i ≠ j → V ∈ K →
      Tendsto (fun n => angularError L F i j k n V) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    by_cases hij : i ≠ j
    · exact (angularError_ae_tendsto hL hs hij hi k hb).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hij h).elim
  filter_upwards [he] with V hv
  by_cases hV : V ∈ K
  · have ht : Tendsto (fun n => ∑ i, ∑ j ∈ Finset.Ioi i, ∑ k, angularError L F i j k n V ^ 2)
        atTop (𝓝 (∑ i : Fin N, ∑ _ ∈ Finset.Ioi i, ∑ _ : Fin 3, (0 : ℝ))) := by
      refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j hj =>
        tendsto_finset_sum _ fun k _ => ?_
      simpa using (hv i j k (Finset.mem_Ioi.mp hj).ne hV).pow 2
    simpa [angularErrorSum,hV] using (ht.div_const (N : ℝ)).div_const (N : ℝ)
  · simp [angularErrorSum,hV]

theorem angularErrorSum_majorant (hK : IsCompact K) (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W) (C : ℝ) :
    ∃ G : Configuration N → ℝ, Integrable G ∧
      ∀ n : ℕ, (∀ V ∈ K, ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) →
      ∀ F : Configuration N → ℝ, Integrable F → (∀ᵐ V ∂volume, |F V| ≤ C) →
      ∀ V, ‖angularErrorSum K L n F V‖ ≤ G V := by
  have ha (i j : Fin N) (k : Fin 3) : ∃ B : ℝ, i ≠ j →
      ∀ F : Configuration N → ℝ, Integrable F → (∀ᵐ W ∂volume, |F W| ≤ C) →
      ∀ (n : ℕ) (V : Configuration N), (∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) →
      |angularError L F i j k n V| ≤ B := by
    by_cases hij : i ≠ j
    · obtain ⟨B,_,h⟩ := angularError_bound hL hs hij k C
      exact ⟨B,fun _ => h⟩
    · exact ⟨0,fun h => (hij h).elim⟩
  choose b hb using ha
  let B := (∑ i, ∑ j ∈ Finset.Ioi i, ∑ k, b i j k ^ 2) / (N : ℝ) / N
  refine ⟨K.indicator (fun _ => B), (integrableOn_const hK.measure_ne_top).integrable_indicator
    hK.measurableSet, fun n hn F hi hu V => ?_⟩
  rw [Real.norm_of_nonneg (angularErrorSum_nonneg _ _ _ _ _)]
  by_cases hv : V ∈ K
  · rw [angularErrorSum,indicator_of_mem hv,indicator_of_mem hv]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun k _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (hb i j k (Finset.mem_Ioi.mp hj).ne F hi hu n V (hn V hv)) 2
  · simp [angularErrorSum,hv]

end FengWangKac
