import FengWangKac.KacReciprocalAlgebra
import FengWangKac.KacReciprocalAngular
import FengWangKac.KacReciprocalError

/-! # Pointwise comparison for the reciprocal entropy -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.KacReciprocal

open SmoothParticle

variable {N n m : ℕ} {ψ : ℝ → ℝ} {F : Configuration N → ℝ}
  {L : Set (Configuration N)} {l : ℝ}

def component (χ : Configuration N → ℝ) (L : Set (Configuration N)) (n : ℕ)
    (F : Configuration N → ℝ) (i j : Fin N) (k : Fin 3) (V : Configuration N) :=
  angular (test χ (roundMollify n F)) i j k V *
    angular (roundMollify n (L.indicator fun W => ‖W i - W j‖⁻¹ ^ 3 * F W)) i j k V

def rate (χ : Configuration N → ℝ) (L : Set (Configuration N)) (n : ℕ)
    (F : Configuration N → ℝ) (V : Configuration N) :=
  (∑ i, ∑ j ∈ Ioi i, ∑ k, component χ L n F i j k V) / N / N

private theorem aggregate (hn : 0 < N) (R d : ℝ)
    (b c e : Fin N → Fin N → Fin 3 → ℝ)
    (hc : 0 ≤ ∑ i, ∑ j ∈ Ioi i, ∑ k, c i j k)
    (h : ∀ i j, i ≠ j → ∀ k, 0 ≤ b i j k + c i j k + R * (e i j k / d)) :
    0 ≤ (∑ i, ∑ j ∈ Ioi i, ∑ k, b i j k) / N / N +
      (∑ i, ∑ j ∈ Ioi i, ∑ k, c i j k) / N +
      R * (((∑ i, ∑ j ∈ Ioi i, ∑ k, e i j k) / N / N) / d) := by
  have hs := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := Ioi i) fun j hj =>
    sum_nonneg (s := univ) fun k _ => h i j (mem_Ioi.mp hj).ne k
  simp only [sum_add_distrib,← mul_sum,← sum_div] at hs
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have ht := div_nonneg (div_nonneg hs (Nat.cast_nonneg N)) (Nat.cast_nonneg N)
  simp only [add_div,mul_div_assoc] at ht
  refine ht.trans (add_le_add (add_le_add le_rfl ?_) (le_of_eq ?_))
  · exact div_le_self (div_nonneg hc (Nat.cast_nonneg N)) hN
  · ring

private theorem component_bound (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Set.Icc 0 1)
    (hu : ContDiff ℝ ∞ (roundMollify n F)) (hp : ∀ W, 0 ≤ roundMollify n F W)
    (V : Configuration N) (hl : 0 < l)
    (i j : Fin N) (ha : l ≤ ‖V i - V j‖⁻¹ ^ 3) (k : Fin 3) :
    0 ≤ component (localEntropyWeight ψ m) L n F i j k V +
          ‖V i - V j‖⁻¹ ^ 3 * angular (diagonalCutoff m) i j k V ^ 2 +
        l⁻¹ * (angularError L F i j k n V ^ 2 / (1+roundMollify n F V)) := by
  have he : angular (roundMollify n (L.indicator fun W => ‖W i - W j‖⁻¹ ^ 3 * F W)) i j k V =
      ‖V i - V j‖⁻¹ ^ 3 * angular (roundMollify n F) i j k V +
      angularError L F i j k n V := by
    rw [angularError]
    ring
  rw [component,angular_test hc hu hp,he]
  exact component_nonneg hl ha (hb _ ((Nat.cast_nonneg N).trans (energy_ge_count V)))
    (diagonalCutoff_range m V) (hp V) _ _ _

theorem point (hn : 0 < N) (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Set.Icc 0 1)
    (hu : ContDiff ℝ ∞ (roundMollify n F)) (hp : ∀ W, 0 ≤ roundMollify n F W)
    (hl : 0 < l)
    (hs : ∀ V ∈ tsupport (localEntropyWeight (N := N) ψ m), ∀ i j, i ≠ j →
        l ≤ ‖V i - V j‖⁻¹ ^ 3)
    (L : Set (Configuration N)) (V : Configuration N) :
    0 ≤ rate (localEntropyWeight ψ m) L n F V +
        cutoffEnergy ψ (diagonalCutoff m) V +
        l⁻¹ * residual (tsupport (localEntropyWeight ψ m)) L n F V := by
  by_cases hv : V ∈ tsupport (localEntropyWeight ψ m)
  · rw [rate,cutoffEnergy,Set.indicator_of_mem (localEntropyWeight_support ψ m hv),
      KacAngularEstimate.collision_angular,residual,angularErrorSum,Set.indicator_of_mem hv]
    exact aggregate hn _ _ _ _ _ (by positivity) (fun i j hij k =>
      component_bound hc hb hu hp V hl i j (hs V hv i j hij) k)
  · have ht : V ∉ tsupport (test (localEntropyWeight ψ m) (roundMollify n F)) :=
      fun h => hv (test_support _ _ h)
    have hr : rate (localEntropyWeight ψ m) L n F V = 0 := by
      simp [rate,component,angular,particleGradient_zero_outside ht]
    have hc₀ : 0 ≤ cutoffEnergy ψ (diagonalCutoff m) V := by
      unfold cutoffEnergy
      exact Set.indicator_nonneg (fun _ _ => collisionForm_nonneg _ _) _
    simp only [hr,residual,angularErrorSum,Set.indicator_of_notMem hv,zero_div,mul_zero,
      zero_add,add_zero]
    exact hc₀

end FengWangKac.KacReciprocal
