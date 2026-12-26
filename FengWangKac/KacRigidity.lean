import FengWangKac.KacEnvelopeDrop
import FengWangKac.KacPerturbation
import FengWangKac.Pinsker

/-!
# Rigidity at the product Maxwellian

A solution trapped between positive Gaussian envelopes and starting
at equilibrium has zero relative entropy at every time. This uses
only the weak equation and the compactly weighted entropy drop.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}

private theorem maxwellian_energy :
    Integrable (fun V : Configuration N => energy V * tensorDensity maxwellian V) := by
  let L := max 2 maxwellianScale⁻¹
  have hL : 2 ≤ L := le_max_left _ _
  refine maxwellian_stationary.integrable_energy_of_gaussian (L := L) (f := maxwellian)
    rfl maxwellian_pos integral_maxwellian ?_ (le_refl 0)
  filter_upwards with v
  refine mul_le_mul (le_max_right _ _) (exp_le_exp.mpr ?_) (exp_pos _).le (by linarith)
  rw [show -‖v‖ ^ 2 / L = -(1 / L) * ‖v‖ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (one_div_le_one_div_of_le zero_lt_two hL))
    (sq_nonneg _)

theorem KacEnvelope.rigid (h : KacEnvelope F) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity maxwellian) (t : ℝ) (ht : 0 ≤ t) :
    F t =ᵐ[volume] tensorDensity maxwellian := by
  let M := tensorDensity (N := N) maxwellian
  have hp (V) : 0 < M V := tensorDensity_pos maxwellian_pos V
  have hi : Integrable (fun V => energy V * F 0 V) := by
    refine maxwellian_energy.congr ?_
    filter_upwards [h₀] with V hV
    rw [hV]
  have hz : entropyDensity (F 0) M =ᵐ[volume] 0 := by
    filter_upwards [h₀] with V hV
    change F 0 V = M V at hV
    simp [entropyDensity,hV,(hp V).ne']
  have he := (h.entropy_contraction hn hF hi).decay (h.integrable_entropy hF hi)
  obtain ⟨hD,hc⟩ := he.contracts hF hi 0 t le_rfl ht (integrable_zero _ _ _ |>.congr hz.symm)
  have hpair : EntropyPair (F t) M := ⟨hF.nonneg t ht,ae_of_all _ hp,hF.mass t ht,
    tensorDensity_mass_one integral_maxwellian,hD⟩
  have hzero : normalizedEntropy (F 0) M = 0 := by
    rw [normalizedEntropy,integral_congr_ae hz]
    simp
  have hnon : normalizedEntropy (F t) M ≤ 0 := hc.trans_eq hzero
  have hdist := hpair.pinsker hn
  rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnon)] at hdist
  have hi' := ((hF.integrable ht).sub (maxwellian_stationary.integrable (N := N) ht)).abs
  have hz' := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun V => abs_nonneg (F t V - M V))
    hi').mp (hdist.antisymm (integral_nonneg fun _ => abs_nonneg _))
  filter_upwards [hz'] with V hV
  exact sub_eq_zero.mp (abs_eq_zero.mp hV)

end FengWangKac
