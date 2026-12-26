import FengWangKac.KacFisherPropagationConsistency
import FengWangKac.GeneratorIntegral
import FengWangKac.WeakLocalizationGenerator

/-!
# Consistency with the singular generator

The averaged regularized generator converges on every smooth compact
test in L¹ of configuration volume. The resulting weak consistency
is uniform over bounded densities, including ones that vary with the
regularization and the time mesh.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {s : ℝ} {φ F W : Configuration N → ℝ}

def regularOperator (s : ℝ) (φ : Configuration N → ℝ) (V : Configuration N) :=
  (∑ a : Choices N, pairOperator a.1 a.2 s φ V) / (2 * N)

theorem regularOperator_smooth (hs : 0 < s) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (regularOperator s φ) :=
  (ContDiff.sum fun a _ => pairOperator_smooth hs hφ a.1 a.2).div_const _

theorem ordered (φ : Configuration N → ℝ) (V : Configuration N) :
    kacGenerator φ V = (∑ a : Choices N, pairGenerator φ V a.1 a.2) / (2 * N) := by
  rw [kacGenerator_ordered,Fintype.sum_prod_type]

def majorant (φ : Configuration N → ℝ) (V : Configuration N) :=
  (∑ a : Choices N, |pairGenerator φ V a.1 a.2|) / (2 * N)

theorem majorant_integrable (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (majorant φ) := by
  refine (integrable_finset_sum _ fun a _ => ?_).div_const _
  by_cases h : a.1 = a.2
  · simp [pairGenerator,h]
  exact (kacPairFlux_divergences hφ hk h).1.abs

theorem regularOperator_ae (hφ : ContDiff ℝ ∞ φ) :
    ∀ᵐ V ∂volume, Tendsto (fun s => regularOperator s φ V) (𝓝[>] 0) (𝓝 (kacGenerator φ V)) ∧
      ∀ s, 0 < s → |regularOperator s φ V| ≤ majorant φ V := by
  have hne : ∀ᵐ V : Configuration N ∂volume, ∀ i j, i ≠ j → V i ≠ V j := by
    simp only [ae_all_iff]
    exact fun i j h => ae_velocities_ne h
  filter_upwards [hne] with V hV
  constructor
  · rw [ordered]
    refine Tendsto.div_const (tendsto_finset_sum _ fun a _ => ?_) _
    by_cases h : a.1 = a.2
    · simp [pairGenerator,h,pairOperator_self]
    exact pairOperator_limit hφ (hV _ _ h)
  · intro s hs
    rw [regularOperator,majorant,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2 * (N:ℝ))]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun a _ => ?_)) (by positivity)
    by_cases h : a.1 = a.2
    · simp [pairGenerator,h,pairOperator_self]
    exact pairOperator_le hs hφ (hV _ _ h)

theorem regularOperator_integrable (hs : 0 < s) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : Integrable (regularOperator s φ) :=
  (majorant_integrable hφ hk).mono' (regularOperator_smooth hs hφ).continuous.aestronglyMeasurable
    ((regularOperator_ae hφ).mono fun V hV => by rw [Real.norm_eq_abs]; exact hV.2 s hs)

def generatorError (s : ℝ) (φ : Configuration N → ℝ) :=
  ∫ V, |regularOperator s φ V - kacGenerator φ V|

theorem generatorError_tendsto (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Tendsto (fun s => generatorError s φ) (𝓝[>] 0) (𝓝 0) := by
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hi := (kacGenerator_integral φ hφ hk).1
  have hd := (majorant_integrable hφ hk).add hi.abs
  have hz : (∫ _ : Configuration N, (0 : ℝ)) = 0 := integral_zero _ _
  nth_rw 3 [← hz]
  refine tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0)
    (F := fun s V => |regularOperator s φ V - kacGenerator φ V|) (fun V => majorant φ V + |kacGenerator φ V|)
    (hs.mono fun s h => ((regularOperator_integrable h hφ hk).sub' hi).abs.aestronglyMeasurable)
    (hs.mono fun s h => (regularOperator_ae hφ).mono fun V hV => ?_) hd
    ((regularOperator_ae hφ).mono fun V hV => ?_)
  · rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hV.2 s h) le_rfl)
  · simpa using (hV.1.sub_const (kacGenerator φ V)).abs

end FengWangKac.KacFisherPropagation
