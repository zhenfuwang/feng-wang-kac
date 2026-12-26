import FengWangKac.KacAngularEstimateBasic

/-!
# Angular entropy estimate at one configuration

Apply scalar absorption to each component and sum over the unordered
particle pairs. The inverse cube times the mollified density must be
bounded below only where the test is supported. No lower bound on the
separation of the whole configuration enters the cutoff error.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.KacAngularEstimate

open SmoothParticle

variable {N n m : ℕ} {ψ : ℝ → ℝ} {F : Configuration N → ℝ}
  {L : Set (Configuration N)} {δ U D l : ℝ}

def component (χ : Configuration N → ℝ) (L : Set (Configuration N)) (n : ℕ)
    (F : Configuration N → ℝ) (i j : Fin N) (k : Fin 3) (V : Configuration N) :=
  angular (test χ (roundMollify n F)) i j k V *
    angular (roundMollify n (L.indicator fun W => ‖W i - W j‖⁻¹ ^ 3 * F W)) i j k V

def rate (χ : Configuration N → ℝ) (L : Set (Configuration N)) (n : ℕ)
    (F : Configuration N → ℝ) (V : Configuration N) :=
  (∑ i, ∑ j ∈ Ioi i, ∑ k, component χ L n F i j k V) / N / N

private theorem aggregate (hn : 0 < N) (w z M R : ℝ)
    (a b c e : Fin N → Fin N → Fin 3 → ℝ)
    (hc : 0 ≤ M * (∑ i, ∑ j ∈ Ioi i, ∑ k, c i j k))
    (h : ∀ i j, i ≠ j → ∀ k, (1-δ) * (w * z ^ 2 * a i j k) ≤
      b i j k + M * c i j k + R * e i j k) :
    (1-δ) * (w * z ^ 2 * ((∑ i, ∑ j ∈ Ioi i, ∑ k, a i j k) / N / N)) ≤
      (∑ i, ∑ j ∈ Ioi i, ∑ k, b i j k) / N / N +
      M * ((∑ i, ∑ j ∈ Ioi i, ∑ k, c i j k) / N) +
      R * ((∑ i, ∑ j ∈ Ioi i, ∑ k, e i j k) / N / N) := by
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := Ioi i) fun j hj =>
    sum_le_sum (s := univ) fun k _ => h i j (mem_Ioi.mp hj).ne k
  simp only [sum_add_distrib,← mul_sum] at hs
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have ht := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs (Nat.cast_nonneg N))
    (Nat.cast_nonneg N)
  simp only [add_div,mul_div_assoc] at ht
  refine ht.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  simp only [← mul_div_assoc]
  exact div_le_self (div_nonneg hc (Nat.cast_nonneg N)) hN

private theorem component_bound (hδ : 0 < δ) (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Set.Icc 0 1)
    (hu : ContDiff ℝ ∞ (roundMollify n F)) (hp : ∀ W, 0 < roundMollify n F W)
    (V : Configuration N) (hub : roundMollify n F V ≤ U)
    (hl : 0 < l) (hd : |log (roundMollify n F V) + 1| ≤ D)
    (i j : Fin N) (ha : l ≤ ‖V i - V j‖⁻¹ ^ 3 * roundMollify n F V) (k : Fin 3) :
    (1-δ) * (ψ (energy V) * diagonalCutoff m V ^ 2 *
      (‖V i - V j‖⁻¹ ^ 3 * angular (fun W => log (roundMollify n F W)) i j k V ^ 2 *
        roundMollify n F V)) ≤
      component (localEntropyWeight ψ m) L n F i j k V +
        ((1 / δ + 1) * 4 * D ^ 2 * U) *
          (‖V i - V j‖⁻¹ ^ 3 * angular (diagonalCutoff m) i j k V ^ 2) +
        ((1 / δ + 1) / l) * angularError L F i j k n V ^ 2 := by
  have he : angular (roundMollify n (L.indicator fun W => ‖W i - W j‖⁻¹ ^ 3 * F W)) i j k V =
      ‖V i - V j‖⁻¹ ^ 3 *
        (roundMollify n F V * angular (fun W => log (roundMollify n F W)) i j k V) +
      angularError L F i j k n V := by
    rw [angularError,angular_u (hu.differentiable (by simp)) hp i j k V]
    ring
  rw [component,angular_test hc hu hp,he]
  exact angular_young hδ (hb _ ((Nat.cast_nonneg N).trans (energy_ge_count V)))
    (diagonalCutoff_range m V) hub hl ha (hp V) hd

theorem point (hn : 0 < N) (hδ : 0 < δ) (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Set.Icc 0 1)
    (hu : ContDiff ℝ ∞ (roundMollify n F)) (hp : ∀ W, 0 < roundMollify n F W)
    (hU : 0 < U) (hl : 0 < l)
    (hs : ∀ V ∈ tsupport (localEntropyWeight ψ m), roundMollify n F V ≤ U ∧
      |log (roundMollify n F V) + 1| ≤ D ∧ ∀ i j, i ≠ j →
        l ≤ ‖V i - V j‖⁻¹ ^ 3 * roundMollify n F V)
    (L : Set (Configuration N)) (V : Configuration N) :
    (1-δ) * (localEntropyWeight ψ m V * dissipationDensity (roundMollify n F)
      (field (roundMollify n F)) V) ≤
      rate (localEntropyWeight ψ m) L n F V +
        ((1 / δ + 1) * 4 * D ^ 2 * U) * cutoffEnergy ψ (diagonalCutoff m) V +
        ((1 / δ + 1) / l) * angularErrorSum (tsupport (localEntropyWeight ψ m)) L n F V := by
  by_cases hv : V ∈ tsupport (localEntropyWeight ψ m)
  · obtain ⟨hub,hd,ha⟩ := hs V hv
    rw [dissipation_angular,localEntropyWeight_apply,rate,cutoffEnergy,
      Set.indicator_of_mem (localEntropyWeight_support ψ m hv),collision_angular,
      angularErrorSum,Set.indicator_of_mem hv]
    exact aggregate hn _ _ _ _ _ _ _ _ (by positivity) (fun i j hij k =>
      component_bound hδ hc hb hu hp V hub hl hd i j (ha i j hij) k)
  · have ht : V ∉ tsupport (test (localEntropyWeight ψ m) (roundMollify n F)) :=
      fun h => hv (test_support _ _ h)
    have hr : rate (localEntropyWeight ψ m) L n F V = 0 := by
      simp [rate,component,angular,particleGradient_zero_outside ht]
    have hc₀ : 0 ≤ cutoffEnergy ψ (diagonalCutoff m) V := by
      unfold cutoffEnergy
      exact Set.indicator_nonneg (fun _ _ => collisionForm_nonneg _ _) _
    rw [hr,image_eq_zero_of_notMem_tsupport hv,zero_mul,mul_zero,zero_add]
    exact add_nonneg (mul_nonneg (by positivity) hc₀)
      (mul_nonneg (by positivity) (angularErrorSum_nonneg _ _ _ _ _))

end FengWangKac.KacAngularEstimate
