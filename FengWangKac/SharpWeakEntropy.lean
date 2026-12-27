import FengWangKac.SharpDefect
import FengWangKac.SharpLowerComparison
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

theorem weak_entropy_with_initial_bound (a : InitialBounds) :
    ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 =ᵐ[volume] tensorDensity (f 0) → ∀ T, 0 ≤ T →
      normalizedEntropy (F T) (tensorDensity (f T)) ≤ A / n * exp (C * T) ∧
        (T ≤ 1 → totalEntropy (F T) (tensorDensity (f T)) ≤ D * (T + 1 / n)) := by
  obtain ⟨b,hb⟩ := LandauUpperTrace.classical_inputs a
  obtain ⟨l,hl,L,hL,U,_,H,_,hu⟩ := LandauUpperTrace.uniform_estimates a
  have hK := zero_lt_one.trans (energyThreshold_gt_one a.gaussian_pos)
  obtain ⟨C,hC,hdef⟩ := static_defect U H (energyThreshold a.L₀) l L 1 hK hl hL one_pos
  have hA := zero_le_two.trans (two_le_highEnergyConstant a.gaussian_pos l hL.le)
  let A := highEnergyConstant a.L₀ l L
  have hA' : 0 ≤ A := hA
  refine ⟨3 + A,by positivity,C,hC,exp C * C + 2 * exp C + A,by positivity,?_⟩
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
  rw [totalEntropy_eq hn,← normalizedEntropy_congr_left heq]
  have hfull := hcore.fullEntropy_le_low hn a.gaussian_pos hl hL T hT
  have hpos := fun t (ht : t ∈ Icc 0 T) => (hp t ht.1).2.1.entropy_nonneg
  have hint := (hrel.loss 0 T le_rfl hT).neg.add (hrel.defect 0 T le_rfl hT)
  have hineq := fun t (ht : t ∈ Icc 0 T) => hrel.inequality 0 t le_rfl ht.1
  suffices h : s.lowEntropy a.L₀ T + A * exp (-2 * (n:ℝ)) ≤ (3+A)/n * exp (C*T) ∧
      (T ≤ 1 → n * (s.lowEntropy a.L₀ T + A * exp (-2 * (n:ℝ))) ≤
        (exp C * C + 2 * exp C + A) * (T + 1/n)) from
    ⟨hfull.trans h.1,fun ht => (mul_le_mul_of_nonneg_left hfull
      (Nat.cast_nonneg n)).trans (h.2 ht)⟩
  have hinit' : s.lowEntropy a.L₀ 0 ≤ 2 / n * exp (-2 * (n:ℝ)) := by
    unfold lowEntropy
    rw [hz]
    exact normalizedEntropy_localized_of_gaussian hn a.gaussian_pos hi.pos hi.mass
      (ae_of_all _ hi.gaussian) (smoothCutoff_measurable _) (smoothCutoff_range _)
      (smoothCutoff_one _)
  refine ⟨entropy_comparison (y := s.lowEntropy a.L₀) hn hT hA hC.le hpos hinit' hint hineq ?_,
    fun ht => Lower.early_entropy_comparison (y := s.lowEntropy a.L₀) hn hT ht hA hC.le
      hpos hinit' hint hineq ?_⟩
  all_goals
    apply ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hrel.spatial] with t ht hd
    obtain ⟨hk,hpair,hP⟩ := hp t (le_of_lt ht)
    obtain ⟨hg,hflux⟩ := he t (le_of_lt ht)
    have hh := (hdef hn (f t) _ _ hg (h.space t ht) hflux hpair hk hP hd.1).2
    rw [one_mul] at hh
    exact neg_add_le_iff_le_add.mpr hh

theorem weak_entropy_rate (a : InitialBounds) :
    ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 =ᵐ[volume] tensorDensity (f 0) → ∀ T, 0 ≤ T →
      normalizedEntropy (F T) (tensorDensity (f T)) ≤ A / n * exp (C * T) := by
  obtain ⟨A,hA,C,hC,_,_,hr⟩ := weak_entropy_with_initial_bound a
  refine ⟨A,hA,C,hC,?_⟩
  intro n hn f σ F hi h hs hnorm hF h₀ T hT
  exact (hr hn f σ F hi h hs hnorm hF h₀ T hT).1

end FengWangKac.Sharp
