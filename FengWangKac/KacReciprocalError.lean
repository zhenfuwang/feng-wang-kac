import FengWangKac.KacRoundErrorSumPointwise
import FengWangKac.KacReciprocalBounds
import FengWangKac.KacReciprocalMajor
import FengWangKac.KacRoundErrorWeighted

/-!
# Integrated angular error for the reciprocal test

The denominator cancels the density factor in the weighted commutator
estimate. The remaining majorant has mass independent of the scale.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace FengWangKac.KacReciprocal

variable {N : ℕ} {K L : Set (Configuration N)} {F : Configuration N → ℝ}

def residual (K L : Set (Configuration N)) (n : ℕ) (F : Configuration N → ℝ)
    (V : Configuration N) := angularErrorSum K L n F V / (1+roundMollify n F V)

theorem residual_nonneg (hp : ∀ᵐ V ∂volume, 0 ≤ F V)
    (K L : Set (Configuration N)) (n : ℕ) (V : Configuration N) :
    0 ≤ residual K L n F V :=
  div_nonneg (angularErrorSum_nonneg _ _ _ _ _) (add_nonneg zero_le_one
    (roundMollify_nonneg hp n V))

private theorem majorization (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W) :
    ∃ B > (0 : ℝ), ∀ K : Set (Configuration N), ∀ n : ℕ,
      (∀ V ∈ K, ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) →
      ∀ F : Configuration N → ℝ, Integrable F → (∀ᵐ V ∂volume, 0 ≤ F V) →
      ∀ V, residual K L n F V ≤ B * major n F V := by
  have ha (i j : Fin N) (k : Fin 3) : ∃ B > (0 : ℝ), i ≠ j →
      ∀ F : Configuration N → ℝ, Integrable F → (∀ᵐ W ∂volume, 0 ≤ F W) →
      ∀ (n : ℕ) (V : Configuration N), (∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) →
      |angularError L F i j k n V| ^ 2 ≤ B * roundMollify n F V * major n F V := by
    by_cases hij : i ≠ j
    · obtain ⟨B,hB,h⟩ := angularError_weighted_bound hL hs hij k
      exact ⟨B,hB,fun _ => h⟩
    · exact ⟨1,zero_lt_one,fun h => (hij h).elim⟩
  choose b hpos hb using ha
  let C := (∑ i, ∑ j ∈ Finset.Ioi i, ∑ k, b i j k) / (N : ℝ) / N
  have hC : 0 ≤ C := by
    refine div_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => (hpos i j k).le
  refine ⟨C+1,by positivity,fun K n hn F hi hp V => ?_⟩
  have hM := major_nonneg hp n V
  by_cases hv : V ∈ K
  · have hu := roundMollify_nonneg hp n V
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM)
    rw [residual,div_le_iff₀ (by positivity),angularErrorSum,indicator_of_mem hv]
    have hh : C * major n F V * (1 + roundMollify n F V) =
        ((∑ i, ∑ j ∈ Finset.Ioi i, ∑ k, b i j k * (1 + roundMollify n F V) *
          major n F V) / (N : ℝ) / N) := by
      simp only [← Finset.sum_mul,C]
      ring
    rw [hh]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun k _ => ?_
    rw [← sq_abs]
    exact (hb i j k (Finset.mem_Ioi.mp hj).ne F hi hp n V (hn V hv)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) (hpos i j k).le) hM)
  · rw [residual,angularErrorSum,indicator_of_notMem hv,zero_div]
    positivity

theorem residual_bounds (hK : IsCompact K) (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ V ∈ K, ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    ∃ B > (0 : ℝ), (∀ᶠ n : ℕ in atTop, ∀ F : Configuration N → ℝ, Integrable F →
      (∀ᵐ V ∂volume, 0 ≤ F V) → (∫ V, F V) = 1 →
      Integrable (residual K L n F) ∧ (∫ V, residual K L n F V) ∈ Icc 0 B) ∧
      ∀ F : Configuration N → ℝ, Integrable F → (∀ᵐ V ∂volume, 0 ≤ F V) →
        Tendsto (fun n => ∫ V, residual K L n F V) atTop (𝓝 0) := by
  obtain ⟨B,hB,hm⟩ := majorization hL hs
  have hi' : ∀ᶠ n : ℕ in atTop, ∀ F : Configuration N → ℝ, Integrable F →
      (∀ᵐ V ∂volume, 0 ≤ F V) → Integrable (residual K L n F) ∧
      ∀ V, residual K L n F V ∈ Icc 0 (B * major n F V) := by
    filter_upwards [hb] with n hn
    intro F hi hp
    have hmeas : Measurable (residual K L n F) :=
      (angularErrorSum_measurable hK hL hs hi n).div
        (measurable_const.add (roundMollify_smooth hi.locallyIntegrable n).continuous.measurable)
    refine ⟨((major_integrable hi n).const_mul B).mono' hmeas.aestronglyMeasurable ?_,
      fun V => ⟨residual_nonneg hp K L n V,hm K n hn F hi hp V⟩⟩
    exact ae_of_all _ fun V => by
      rw [Real.norm_of_nonneg (residual_nonneg hp K L n V)]
      exact hm K n hn F hi hp V
  refine ⟨B,hB,?_,fun F hi hp => vanish hi hp hB (hi'.mono fun _ h => h F hi hp) ?_⟩
  · filter_upwards [hi'] with n hn
    intro F hi hp hmass
    obtain ⟨hr,h⟩ := hn F hi hp
    refine ⟨hr,integral_nonneg fun V => (h V).1,?_⟩
    have hle := integral_mono hr ((major_integrable hi n).const_mul B) (fun V => (h V).2)
    simpa only [integral_const_mul,major_mass hi,hmass,mul_one] using hle
  · filter_upwards [angularErrorSum_ae_tendsto hL hs hb hi] with V hv
    exact squeeze_zero (fun n => residual_nonneg hp K L n V)
      (fun n => div_le_self (angularErrorSum_nonneg K L n F V)
        (le_add_of_nonneg_right (roundMollify_nonneg hp n V))) hv

end FengWangKac.KacReciprocal
