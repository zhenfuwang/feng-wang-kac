import FengWangKac.KacReciprocalIntegral
import FengWangKac.KacReciprocalLimit

/-!
# Contraction for every probability-valued weak particle solution

The angular commutator is removed at a fixed diagonal cutoff. Only the
cutoff energy survives, with coefficient one independent of the cutoff.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped ContDiff Topology

namespace FengWangKac

open KacReciprocal SmoothParticle

variable {N : ℕ} {ψ : ℝ → ℝ}

private theorem angular_coefficient_lower (N : ℕ) (hk : HasCompactSupport ψ) :
    ∃ l > (0 : ℝ), ∀ m : ℕ, ∀ V ∈ tsupport (localEntropyWeight (N := N) ψ m),
      ∀ i j, i ≠ j → l ≤ ‖V i - V j‖⁻¹ ^ 3 := by
  have hK : IsCompact (tsupport (ψ ∘ energy (N := N))) := hasCompactSupport_comp_energy hk
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := 2 * |R| + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B⁻¹ ^ 3,by positivity,?_⟩
  intro m V hv i j hij
  have hr : ‖V‖ ≤ |R| := (hR V (localEntropyWeight_support ψ m hv)).trans (le_abs_self _)
  have hm : ‖V i - V j‖ ≤ B := by
    apply (norm_sub_le _ _).trans
    unfold B
    linarith only [(norm_le_pi_norm V i).trans hr,(norm_le_pi_norm V j).trans hr]
  have hp : 0 < ‖V i - V j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((localEntropyWeight_distinct ψ m V hv).ne hij))
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hp hm) 3

theorem reciprocal_estimate (hn : 0 < N) : ReciprocalEstimate N := by
  intro ψ hc hk hb m
  obtain ⟨l,hl,ha⟩ := angular_coefficient_lower N hk
  let K := tsupport (localEntropyWeight (N := N) ψ m)
  have hK : IsCompact K := localEntropyWeight_compact hk m
  obtain ⟨L,hL,_,hs,hbuf⟩ := exists_particle_buffer hK (localEntropyWeight_distinct ψ m)
  obtain ⟨B,hB,hbound,ht⟩ := residual_bounds hK hL hs hbuf
  refine ⟨l⁻¹ * B,by positivity,fun n F => l⁻¹ * ∫ V, residual K L n F V,?_,?_⟩
  · filter_upwards [hbound,hbuf] with n hnb hn' F hi hf hm
    obtain ⟨he,h₀,h₁⟩ := hnb F hi hf hm
    refine ⟨⟨mul_nonneg (by positivity) h₀,mul_le_mul_of_nonneg_left h₁ (by positivity)⟩,?_⟩
    exact integrated hn hc hk hb hi (roundMollify_nonneg hf n) hl (ha m) hL hs hn' he
  · intro F hi hf _
    simpa only [mul_zero] using (ht F hi hf).const_mul l⁻¹

theorem IsWeakKacSolution.reciprocal_contraction {F : ℝ → Configuration N → ℝ}
    (hF : IsWeakKacSolution F) (hn : 0 < N) : ReciprocalContraction F :=
  reciprocal_contraction_of_estimate hn (reciprocal_estimate hn) hF

end FengWangKac
