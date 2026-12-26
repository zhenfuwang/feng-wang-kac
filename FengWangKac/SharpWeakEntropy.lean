import FengWangKac.SharpDefect
import FengWangKac.SharpEntropyComparison
import FengWangKac.LowEnergyWeak
import FengWangKac.WeakParticleRates

/-!
# The inverse particle number rate for arbitrary weak particle solutions

Use the interval entropy law on the low-energy branch. The high-energy
branch costs exponentially little by the original localization argument.
All constants are chosen before fixing a solution, time or particle number.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp
open LocalizedFlow

theorem weak_entropy_rate (a : InitialBounds) :
    ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 =ᵐ[volume] tensorDensity (f 0) → ∀ T, 0 ≤ T →
      normalizedEntropy (F T) (tensorDensity (f T)) ≤ A / n * exp (C * T) := by
  obtain ⟨b,hb⟩ := LandauUpperTrace.classical_inputs a
  obtain ⟨l,hl,L,hL,U,_,H,_,hu⟩ := LandauUpperTrace.uniform_estimates a
  have hK := zero_lt_one.trans (energyThreshold_gt_one a.gaussian_pos)
  obtain ⟨C,hC,hdef⟩ := static_defect U H (energyThreshold a.L₀) l L 1 hK hl hL one_pos
  have hA := zero_le_two.trans (two_le_highEnergyConstant a.gaussian_pos l hL.le)
  refine ⟨3 + highEnergyConstant a.L₀ l L,by positivity,C,hC,?_⟩
  intro n hn f σ F hi h hs hnorm hF h₀ T hT
  obtain ⟨G,hG,hinit,hunique,hw⟩ := hi.exists_unique_weak_kac hn
  let s : LocalizedFlow n := ⟨f,G,0⟩
  have hf := h.upper_trace hi hs hnorm
  have he := hu f hf
  have hE := hG.integrable_energy_of_gaussian hinit hi.pos hi.mass
    (ae_of_all _ hi.gaussian) le_rfl
  have hcore : s.Core a.L₀ l L := core_of_compact hn (hb f hf) hinit hG hw
    (hw.entropy_contraction hn hG hE) (fun t ht => (he t ht).1)
  have hlow := (hcore.branches hn a.gaussian_pos).1
  have hz : s.low a.L₀ 0 = lowEnergyProduct a.L₀ (f 0) := by
    unfold LocalizedFlow.low
    rw [hcore.product_initial]
    rfl
  obtain ⟨P,hp,hrel⟩ := hlow.low_energy_interval_of_cutoff hn hi h hs hnorm
    (Filter.EventuallyEq.of_eq hz)
  have heq := hunique hF ((Filter.EventuallyEq.of_eq hinit).trans h₀.symm) T hT
  rw [← normalizedEntropy_congr_left heq]
  refine (hcore.fullEntropy_le_low hn a.gaussian_pos hl hL T hT).trans ?_
  refine entropy_comparison (y := s.lowEntropy a.L₀) hn hT hA hC.le
    (fun t ht => (hp t ht.1).2.1.entropy_nonneg) ?_
    ((hrel.loss 0 T le_rfl hT).neg.add (hrel.defect 0 T le_rfl hT))
    (fun t ht => hrel.inequality 0 t le_rfl ht.1) ?_
  · unfold lowEntropy
    rw [hz]
    exact normalizedEntropy_localized_of_gaussian hn a.gaussian_pos hi.pos hi.mass
      (ae_of_all _ hi.gaussian) (smoothCutoff_measurable _) (smoothCutoff_range _)
      (smoothCutoff_one _)
  · apply ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hrel.spatial] with t ht hd
    obtain ⟨hk,hpair,hP⟩ := hp t (le_of_lt ht)
    obtain ⟨hg,hflux⟩ := he t (le_of_lt ht)
    have hh := (hdef hn (f t) _ _ hg (h.space t ht) hflux hpair hk hP hd.1).2
    rw [one_mul] at hh
    exact neg_add_le_iff_le_add.mpr hh

end FengWangKac.Sharp
