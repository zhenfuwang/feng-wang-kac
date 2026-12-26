import FengWangKac.KacRoundErrorBound

/-!
# Vanishing angular commutator

Inside a collision-free neighborhood the commutator is uniformly
bounded on bounded densities. Its action on constants is zero. Thus
the mean absolute oscillation of the density controls the error and
Lebesgue differentiation gives almost everywhere convergence.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace FengWangKac

open KacRoundError

variable {N : ℕ} {K L : Set (Configuration N)} {i j : Fin N}
  {F : Configuration N → ℝ}

/-- The bound is common to all observation sets with the same buffer L.
It is independent of the density and the mollification scale. -/
theorem angularError_bound (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hij : i ≠ j) (k : Fin 3) (C : ℝ) :
    ∃ B > (0 : ℝ), ∀ F : Configuration N → ℝ, Integrable F →
      (∀ᵐ W ∂volume, |F W| ≤ C) → ∀ (n : ℕ) (V : Configuration N),
      (∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) → |angularError L F i j k n V| ≤ B := by
  obtain ⟨A,hA,ha⟩ := kernel_bound hL hs hij k
  refine ⟨A * (|C| + 1),by positivity,fun F hi hu n V hb => ?_⟩
  have hg := Integrable.of_integral_ne_zero ((roundMajor_shift_mass n V).trans_ne one_ne_zero)
  rw [error_integral hL hs hij hi k hb,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hg.const_mul A).mul_const (|C| + 1)) ?_).trans_eq ?_
  · filter_upwards [hu] with W hw
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (ha n V hb W) (hw.trans ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _)
      (mul_nonneg hA.le (roundMajor_nonneg _ _))
  · rw [integral_mul_const,integral_const_mul,roundMajor_shift_mass,mul_one]

/-- At a Lebesgue point of the density the centered commutator vanishes. -/
theorem angularError_ae_tendsto (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hij : i ≠ j) (hi : Integrable F) (k : Fin 3)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ V ∈ K, ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    ∀ᵐ V ∂volume, V ∈ K → Tendsto (fun n => angularError L F i j k n V) atTop (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := kernel_bound hL hs hij k
  filter_upwards [roundMajor_oscillation_ae hi.locallyIntegrable] with V hv hV
  have ht := hv.const_mul A
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hb] with n hn
  have hg : LocallyIntegrable (fun W => |F W - F V|) volume := by
    intro X
    obtain ⟨s,hs',hi'⟩ := (hi.locallyIntegrable.sub (locallyIntegrable_const (F V))) X
    exact ⟨s,hs',hi'.norm⟩
  rw [error_centered hL hs hij hi k (hn V hV),← integral_const_mul]
  apply norm_integral_le_of_norm_le ((roundMajor_integrand hg n V).const_mul A)
  filter_upwards with W
  rw [Real.norm_eq_abs,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha n V (hn V hV) W) (abs_nonneg _)

end FengWangKac
