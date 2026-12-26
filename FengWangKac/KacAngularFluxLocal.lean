import FengWangKac.KacAngularFluxDifferentiation
import FengWangKac.KacAngularGenerator
import FengWangKac.KacRoundErrorWeight
import FengWangKac.KacTestRegularity

/-!
# The local mollified generator in angular coordinates

On a closed buffer of configurations with no collisions, the inverse
cube of each relative speed is bounded. It can therefore be placed
inside the convolution, with no weak derivatives of the density.
-/

noncomputable section
open MeasureTheory Finset Metric
open scoped ContDiff

namespace FengWangKac

variable {N n : ℕ} {F : Configuration N → ℝ} {L : Set (Configuration N)}
  {V : Configuration N}

namespace KacAngularFlux

theorem integral_triples (p : Fin N → Fin N → Fin 3 → Configuration N → ℝ)
    (hi : ∀ i j, i ≠ j → ∀ k, Integrable (p i j k)) :
    (∫ W, (∑ i, ∑ j ∈ Ioi i, ∑ k, p i j k W) / N) =
      (∑ i, ∑ j ∈ Ioi i, ∑ k, ∫ W, p i j k W) / N := by
  have hq (i j : Fin N) (hij : i ≠ j) : Integrable (fun W => ∑ k, p i j k W) :=
    integrable_finset_sum _ fun k _ => hi i j hij k
  have hp (i : Fin N) : Integrable (fun W => ∑ j ∈ Ioi i, ∑ k, p i j k W) :=
    integrable_finset_sum _ fun j hj => hq i j (mem_Ioi.mp hj).ne
  rw [integral_div, integral_finset_sum _ (fun i _ => hp i)]
  refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => ?_)
  rw [integral_finset_sum _ (fun j hj => hq i j (mem_Ioi.mp hj).ne)]
  exact sum_congr rfl fun j hj => integral_finset_sum _ fun k _ => hi i j (mem_Ioi.mp hj).ne k

theorem support_subset (hL : IsCompact L)
    (hb : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    tsupport (fun W => roundBump n (V-W)) ⊆ L := by
  refine closure_minimal ?_ hL.isClosed
  intro W hW
  have hw : V-W ∈ Function.support (roundBump n) := hW
  have h := roundBump_tsupport n (subset_tsupport _ hw)
  rw [mem_closedBall,dist_zero_right] at h
  exact hb W h

theorem generator_expand (F : Configuration N → ℝ)
    {φ : Configuration N → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ L) (hd : ∀ W ∈ L, Function.Injective W) (W : Configuration N) :
    kacGenerator φ W * F W =
      (∑ i, ∑ j ∈ Ioi i, ∑ k, angular (angular φ i j k) i j k W *
        L.indicator (fun Y => ‖Y i - Y j‖⁻¹ ^ 3 * F Y) W) / N := by
  by_cases hw : W ∈ L
  · rw [kacGenerator_eq_angular hφ (hd W hw),div_mul_eq_mul_div]
    simp only [Set.indicator_of_mem hw,sum_mul,mul_sum]
    refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_)
    ring
  · have h : W ∉ tsupport φ := fun hx => hw (hs hx)
    simp [kacGenerator_zero_outside h,Set.indicator_of_notMem hw]

end KacAngularFlux

open KacAngularFlux

/-- Pointwise angular formula on the interior region of the buffer. -/
theorem roundMollifiedRate_eq (hi : Integrable F)
    (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hb : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    (∫ W, kacGenerator (fun Y => roundBump n (V-Y)) W * F W) =
      (∑ i, ∑ j ∈ Ioi i, ∑ k, angular (angular
        (roundMollify n (L.indicator fun Y => ‖Y i - Y j‖⁻¹ ^ 3 * F Y)) i j k) i j k V) / N := by
  let ψ := fun W => roundBump n (V-W)
  let g := fun i j => L.indicator (fun W => ‖W i - W j‖⁻¹ ^ 3 * F W)
  let p := fun i j k W => angular (angular ψ i j k) i j k W * g i j W
  have hψ : ContDiff ℝ ∞ ψ := (roundBump_smooth n).comp (contDiff_const.sub contDiff_id)
  have hg (i j : Fin N) (hij : i ≠ j) : Integrable (g i j) :=
    KacRoundError.integrable_indicator hL hd hij hi
  have he (i j : Fin N) (hij : i ≠ j) (k : Fin 3) :=
    angular_sq_roundMollify (hg i j hij) n i j k V
  have hr : (∫ W, kacGenerator ψ W * F W) = ∫ W, (∑ i, ∑ j ∈ Ioi i, ∑ k, p i j k W) / N :=
    congrArg (fun f : Configuration N → ℝ => ∫ W, f W)
      (funext (generator_expand F hψ (support_subset hL hb) hd))
  refine hr.trans ((integral_triples p (fun i j hij k => (he i j hij k).1)).trans ?_)
  exact congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
    sum_congr rfl fun k _ => (he i j (mem_Ioi.mp hj).ne k).2.symm)

end FengWangKac
