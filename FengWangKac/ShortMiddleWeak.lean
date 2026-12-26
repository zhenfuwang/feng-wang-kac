import FengWangKac.ShortMiddleContinuity
import FengWangKac.ParticleEntropyLimitCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Removing compact support from the particle test

The radial cutoff commutes with the generator. Its removal in the time
integral uses only a common weighted L¹ bound on the frozen generator.
In particular, no jointly measurable density in particle time is needed.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.ShortMiddle.ParticlePath

open ParticleEntropyLimit

variable {N : ℕ} {L : ℝ} {D : ℝ → Configuration N → ℝ}
  {φ : Configuration N → ℝ}

private def cut (n : ℕ) := truncate (fun _ => 1) n

private theorem cut_range (n : ℕ) (V : Configuration N) : cut n (energy V) ∈ Icc 0 1 :=
  ParticleEntropyLimit.range (fun _ _ => ⟨zero_le_one,le_rfl⟩) n _ (energy_nonneg V)

private theorem cut_limit {g : Configuration N → ℝ} (hi : Integrable g) :
    Tendsto (fun n => ∫ V, cut n (energy V) * g V) atTop (𝓝 (∫ V, g V)) := by
  simpa only [one_mul,cut] using integral_limit (ψ := fun _ => 1) contDiff_const
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) hi

private theorem weak_cut (h : ParticlePath L D) (hφ : ContDiff ℝ ∞ φ)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun r => ∫ V, cut n (energy V) * (kacGenerator φ V * D r V)) volume 0 t ∧
    (∫ V, cut n (energy V) * (φ V * D t V)) =
      (∫ V, cut n (energy V) * (φ V * D 0 V)) +
      ∫ r in (0 : ℝ)..t, ∫ V, cut n (energy V) * (kacGenerator φ V * D r V) := by
  let X : Configuration N → ℝ := (cut n ∘ energy) * φ
  have hc : ContDiff ℝ ∞ (cut n) := smooth contDiff_const n
  have hk : HasCompactSupport X :=
    (hasCompactSupport_comp_energy (compact (fun _ => 1) n)).mul_right
  have he (r : ℝ) : (∫ V, kacGenerator X V * D r V) =
      ∫ V, cut n (energy V) * (kacGenerator φ V * D r V) := by
    refine integral_congr_ae ?_
    filter_upwards [kacGenerator_mul_energy_ae (hc.differentiable (by simp)) hφ] with V hv
    unfold X
    rw [hv,mul_assoc]
  have hx (r : ℝ) : (∫ V, X V * D r V) = ∫ V, cut n (energy V) * (φ V * D r V) :=
    integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _)
  have hh := h.weak X ((hc.comp contDiff_energy).mul hφ) hk t ht
  simp_rw [he,hx] at hh
  exact hh

theorem weak_unbounded (h : ParticlePath L D) (hφ : ContDiff ℝ ∞ φ)
    (hi : Integrable (fun V => φ V * majorant L V))
    (hj : Integrable (fun V => kacGenerator φ V * majorant L V)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ V, φ V * D t V) =
      (∫ V, φ V * D 0 V) + ∫ r in (0 : ℝ)..t, ∫ V, kacGenerator φ V * D r V := by
  let B := ∫ V, ‖kacGenerator φ V * majorant L V‖
  let G (n : ℕ) (r : ℝ) := ∫ V, cut n (energy V) * (kacGenerator φ V * D r V)
  have hm (n : ℕ) : IntegrableOn (G n) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (h.weak_cut hφ n ht).1
  have hb (n : ℕ) : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖G n r‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    refine norm_integral_le_of_norm_le hj.norm ?_
    filter_upwards [h.le r hr.1.le] with V hv
    have hn := cut_range n V
    rw [norm_mul,Real.norm_of_nonneg hn.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hn.2).trans ?_
    rw [norm_mul,norm_mul,Real.norm_of_nonneg hv.1,Real.norm_of_nonneg (majorant_pos h.pos V).le]
    exact mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)
  have hg : Tendsto (fun n => ∫ r in (0 : ℝ)..t, G n r) atTop
      (𝓝 (∫ r in (0 : ℝ)..t, ∫ V, kacGenerator φ V * D r V)) := by
    simp_rw [intervalIntegral.integral_of_le ht]
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (hm n).aestronglyMeasurable)
      (integrableOn_const measure_Ioc_lt_top.ne) hb ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact cut_limit (h.integrate hj r hr.1.le)
  apply tendsto_nhds_unique (cut_limit (h.integrate hi t ht))
  exact ((cut_limit (h.integrate hi 0 le_rfl)).add hg).congr'
    (Eventually.of_forall fun n => (h.weak_cut hφ n ht).2.symm)

theorem hasDerivAt_test (h : ParticlePath L D) (hφ : ContDiff ℝ ∞ φ)
    (hi : Integrable (fun V => φ V * majorant L V))
    (hj : Integrable (fun V => kacGenerator φ V * majorant L V)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ V, φ V * D r V) (∫ V, kacGenerator φ V * D t V) t := by
  have hc := (h.continuous_expectation (show 0 ≤ t+1 by linarith) hj).mono Ioo_subset_Icc_self
  have hmem : t ∈ Ioo 0 (t+1) := ⟨ht,by linarith⟩
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((h.continuous_expectation ht.le hj).intervalIntegrable_of_Icc ht.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t hmem)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hmem))
  apply (hd.const_add (∫ V, φ V * D 0 V)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact h.weak_unbounded hφ hi hj (le_of_lt hr)

end FengWangKac.ShortMiddle.ParticlePath
