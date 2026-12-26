import FengWangKac.DefectObstructionMass
import FengWangKac.BranchEntropy
import FengWangKac.RareEvent
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Finite relative entropy of the singular two-particle law

Polar integration reduces the logarithmic correction at the collision
diagonal to the integrability of the logarithm on a bounded interval.
-/

noncomputable section
open MeasureTheory Real Metric Set

namespace FengWangKac.DefectObstruction

private def logSingular (R : ℝ) : Velocity → ℝ :=
  (closedBall 0 R).indicator (fun z => (‖z‖ ^ 2)⁻¹ * log ((‖z‖ ^ 2)⁻¹))

private theorem log_integrable {R : ℝ} (hR : 0 ≤ R) : Integrable (logSingular R) := by
  let g := (Iic R).indicator (fun r : ℝ => (r ^ 2)⁻¹ * log ((r ^ 2)⁻¹))
  have heq : logSingular R = fun v => g ‖v‖ := by
    ext v
    simp [g,logSingular,indicator, mem_closedBall]
  rw [heq, integrable_fun_norm_addHaar]
  have hi : IntegrableOn log (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp intervalIntegral.intervalIntegrable_log'
  have h := IntegrableOn.integrable_indicator (hi.const_mul (-2)) measurableSet_Ioc
  refine h.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases hR' : r ≤ R
  · simp [g,hR',hr',Velocity,hr'.ne',log_inv,log_pow]
  · simp [g,hR']

theorem raw_log_integrable : Integrable (fun V => raw V * log (raw V)) := by
  let B := closedBall (0:Velocity) 4
  have hB : Integrable (B.indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have h := ((measurePreserving_sub_prod (volume : Measure Velocity) volume).comp
    (volume_preserving_finTwoArrow Velocity)).integrable_comp_of_integrable
      ((log_integrable (by norm_num : (0:ℝ) ≤ 8)).mul_prod hB)
  have hE := (lowEnergy_isCompact 5 2).measurableSet
  refine (h.indicator hE).congr ?_
  filter_upwards with V
  by_cases hv : V ∈ lowEnergy 5 2
  · have hv' : ‖V‖ ≤ 4 := by
      have he : energy V ≤ 5 * (2:ℕ) := hv
      norm_num at he
      nlinarith [norm_sq_le_energy V]
    have hw : V 1 ∈ B := by simpa [B] using (norm_le_pi_norm V 1).trans hv'
    have hz : V 0 - V 1 ∈ closedBall (0:Velocity) 8 := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm V 0, norm_le_pi_norm V 1])
    rw [indicator_of_mem hv, raw, indicator_of_mem hv]
    change logSingular 8 (V 0 - V 1) * B.indicator (fun _ => (1:ℝ)) (V 1) = _
    rw [logSingular, indicator_of_mem hz, indicator_of_mem hw, mul_one]
  · simp [raw,indicator_of_notMem hv]

def mass := ∫ V, raw V

theorem mass_pos : 0 < mass := by
  have hn : ∀ᵐ V ∂volume, 0 ≤ raw V := ae_of_all _ raw_nonneg
  refine (integral_nonneg_of_ae hn).lt_of_ne ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hn raw_integrable).mp hz.symm
  apply positive_raw
  refine (integrable_zero _ _ _).congr ?_
  filter_upwards [he] with V hV
  simp [hV]

def density (V) := mass⁻¹ * raw V

theorem density_support : Function.support density ⊆ lowEnergy 5 2 := by
  intro V hv
  exact raw_support (fun h => hv (by simp [density,h]))

theorem density_nonneg (V) : 0 ≤ density V :=
  mul_nonneg (inv_pos.mpr mass_pos).le (raw_nonneg _)

theorem density_mass : (∫ V, density V) = 1 := by
  unfold density
  rw [integral_const_mul]
  exact inv_mul_cancel₀ mass_pos.ne'

theorem entropy_pair {f : Velocity → ℝ} (hp : ∀ v, 0 < f v)
    (hc : Continuous f) (hm : ∫ v, f v = 1) :
    EntropyPair density (tensorDensity f) := by
  let G := tensorDensity (N := 2) f
  have hg : ∀ V, 0 < G V := tensorDensity_pos hp
  have hlog : Continuous (fun V => log (G V)) :=
    (show Continuous G by unfold G tensorDensity; fun_prop).log fun V => (hg V).ne'
  have hi := integrable_mul_lowEnergy raw_integrable raw_support hlog
  have hraw : Integrable (entropyDensity raw G) := by
    refine (raw_log_integrable.sub hi).congr ?_
    filter_upwards with V
    by_cases hz : raw V = 0
    · simp [entropyDensity,hz]
    simp only [entropyDensity, Pi.sub_apply, log_div hz (hg V).ne']
    ring
  refine ⟨ae_of_all _ density_nonneg,ae_of_all _ hg,density_mass,?_,?_⟩
  · rw [integral_tensorDensity,hm,one_pow]
  · exact integrable_entropyDensity_mul (r := fun _ => mass⁻¹) (b := mass⁻¹) measurable_const
      (ae_of_all _ fun _ => ⟨(inv_pos.mpr mass_pos).le,le_rfl⟩)
      raw_integrable (ae_of_all _ hg) hraw

end FengWangKac.DefectObstruction
