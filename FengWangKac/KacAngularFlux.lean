import FengWangKac.KacAngularFluxLocal

/-!
# Testing the radial mollification of the Kac generator

A single angular integration by parts leaves only first derivatives of
the convolution and of the spatial test. No differentiability or Fisher
information of the original density is assumed.
-/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff

namespace FengWangKac

open KacAngularFlux

variable {N n : ℕ} {F φ : Configuration N → ℝ} {K L : Set (Configuration N)}

/-- The translated kernel must remain inside a compact collision-free
buffer for every observation point in the support of the test. -/
theorem integral_roundMollifiedRate (hi : Integrable F)
    (hK : IsCompact K) (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hb : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    (hφ : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ K) :
    (∫ V, φ V * (∫ W, kacGenerator (fun Y => roundBump n (V-Y)) W * F W)) =
      -(∑ i, ∑ j ∈ Ioi i, ∑ k, ∫ V, angular φ i j k V *
        angular (roundMollify n (L.indicator fun W => ‖W i - W j‖⁻¹ ^ 3 * F W)) i j k V) / N := by
  let B := fun i j => roundMollify n (L.indicator fun W => ‖W i - W j‖⁻¹ ^ 3 * F W)
  let p := fun i j k V => φ V * angular (angular (B i j) i j k) i j k V
  have hk := HasCompactSupport.of_support_subset_isCompact hK hs
  have ha (i j : Fin N) (hij : i ≠ j) (k : Fin 3) : ContDiff ℝ ∞ (angular (B i j) i j k) :=
    contDiff_angular (roundMollify_smooth
      (KacRoundError.integrable_indicator hL hd hij hi).locallyIntegrable n) i j k
  have hp (i j : Fin N) (hij : i ≠ j) (k : Fin 3) : Integrable (p i j k) :=
    (hφ.continuous.mul (contDiff_angular (ha i j hij k) i j k).continuous).integrable_of_hasCompactSupport
      hk.mul_right
  have hr (V : Configuration N) :
      φ V * (∫ W, kacGenerator (fun Y => roundBump n (V-Y)) W * F W) =
        (∑ i, ∑ j ∈ Ioi i, ∑ k, p i j k V) / N := by
    by_cases h : φ V = 0
    · simp [p,h]
    rw [roundMollifiedRate_eq hi hL hd (hb V (hs h)),← mul_div_assoc]
    simp only [mul_sum,p,B]
  simp_rw [hr]
  rw [integral_triples p hp,← sum_neg_distrib]
  refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => ?_)
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_angular_mul hφ hk (ha i j (mem_Ioi.mp hj).ne k),neg_neg]

end FengWangKac
