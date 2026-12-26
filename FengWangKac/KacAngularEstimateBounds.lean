import FengWangKac.KacRoundBounds
import FengWangKac.SmoothParticleIntegrability

/-!
# Uniform constants for the angular entropy estimate

The support of the energy cutoff bounds every relative speed from
above. Together with a local lower bound on the regularized density
this gives a single positive lower bound for all weighted pair densities
throughout the sequence of diagonal cutoffs.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.KacAngularEstimate

variable {N : ℕ} {ψ : ℝ → ℝ} {C c D d : ℝ}

theorem envelope_abs {F : Configuration N → ℝ} (hC : 0 < C) (hc : 0 < c) (hd : 0 < d)
    (hb : ∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) :
    ∀ᵐ V ∂volume, |F V| ≤ C := by
  filter_upwards [hb] with V hv
  rw [abs_of_pos ((mul_pos hd (exp_pos _)).trans_le hv.1)]
  exact hv.2.trans (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      ((Nat.cast_nonneg N).trans (energy_ge_count V)))))

theorem uniform_bounds (N : ℕ) (hk : HasCompactSupport ψ)
    (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d) :
    ∃ l > (0 : ℝ), ∃ H : ℝ, ∀ F : Configuration N → ℝ, Integrable F →
      (∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) →
      ∀ n m : ℕ, ∀ V ∈ tsupport (localEntropyWeight ψ m), roundMollify n F V ≤ C ∧
        |log (roundMollify n F V) + 1| ≤ H ∧ ∀ i j, i ≠ j →
          l ≤ ‖V i - V j‖⁻¹ ^ 3 * roundMollify n F V := by
  have hK : IsCompact (tsupport (ψ ∘ energy (N := N))) := hasCompactSupport_comp_energy hk
  obtain ⟨a,ha,hg⟩ := roundMollify_compact_bounds hC hc hD hd hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := 2 * |R| + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B⁻¹ ^ 3 * a,by positivity,1 + |log a| + |log C|,?_⟩
  intro F hi hb n m V hv
  have hv' := localEntropyWeight_support ψ m hv
  obtain ⟨hl,hu⟩ := hg F hi hb n V hv'
  refine ⟨hu,?_,?_⟩
  · rw [abs_le]
    constructor
    · linarith only [log_le_log ha hl,neg_le_abs (log a),abs_nonneg (log C)]
    · linarith only [log_le_log (ha.trans_le hl) hu,le_abs_self (log C),abs_nonneg (log a)]
  · intro i j hij
    have hr : ‖V‖ ≤ |R| := (hR V hv').trans (le_abs_self _)
    have hm : ‖V i - V j‖ ≤ B := by
      apply (norm_sub_le _ _).trans
      unfold B
      linarith only [(norm_le_pi_norm V i).trans hr,(norm_le_pi_norm V j).trans hr]
    have hp : 0 < ‖V i - V j‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr ((localEntropyWeight_distinct ψ m V hv).ne hij))
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by
      simpa only [one_div] using one_div_le_one_div_of_le hp hm) 3) hl ha.le (by positivity)

end FengWangKac.KacAngularEstimate
