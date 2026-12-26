import FengWangKac.BoundedEntropyDrop
import FengWangKac.SmoothParticleTested
import FengWangKac.BoundedEntropyCore

/-!
# Low-energy entropy inequality for a weak particle solution

The proof works between any two Gaussian envelopes. Their constants may depend
on the particle count. The constants in the final estimate are chosen
from the one-particle data only.
-/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.LocalizedFlow

open SmoothParticle

variable {N : ℕ} {s : LocalizedFlow N} {a : InitialBounds} {b : LandauBounds}
  {L l U C c R : ℝ}

theorem Core.smooth_mass (h : s.Core L l U) (t : ℝ) (ht : 0 ≤ t) :
    mass (smoothLowWeight L N ∘ energy) (s.F t) = s.retained L := by
  have he : smoothLowWeight L N ∘ energy (N := N) = energyCutoff (smoothCutoff L) :=
    funext (smoothLowWeight_energy L)
  rw [he]
  have hm : (∫ V, s.reference 0 V) = 1 := tensorDensity_mass_one (h.profile 0 le_rfl).mass
  exact (h.energy_law t ht).cutoffMass_eq
    (Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero))
    (smoothCutoff_measurable L) (smoothCutoff_range L)

theorem Core.lowRate_eq (h : s.Core L l U) (t : ℝ) (ht : 0 ≤ t) :
    s.lowRate L C c R t = demand (s.f t) C c R (smoothLowWeight L N ∘ energy) (s.F t) := by
  unfold demand lowRate lowEntropy
  rw [h.smooth_mass t ht,low_eq_smoothLowWeight]
  rfl

theorem lowRate_tested (hn : 0 < N) (hu : ClassicalInputs a b s.f)
    (hw : KacEnvelope s.F) (hl : 0 < l) (hU : 0 < U)
    (h : s.Core a.L₀ l U)
    (he : Estimate b.G b.H (energyThreshold a.L₀) l U C c) (hR : 0 < R)
    (t : ℝ) (ht : 0 < t) :
    IteratedIntegral.Tested (cost s.F (smoothLowWeight a.L₀ N))
      (error N (smoothLowWeight a.L₀ N)) t (s.lowRate a.L₀ C c R t) := by
  obtain ⟨A,hA,α,hα,D,hD,d,hd,hb⟩ := hw
  have hi := h.kac.integrable ht.le
  have hbound : ∀ᵐ V ∂volume, s.F t V ∈ Icc 0 A := by
    filter_upwards [hb t ht.le] with V hv
    exact ⟨(mul_pos hd (exp_pos _)).le.trans hv.1,
      hv.2.trans (mul_le_of_le_one_right hA.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le)
          ((Nat.cast_nonneg N).trans (energy_ge_count V)))))⟩
  have hf := h.profile t ht.le
  have hJ := (hf.meanFlux_regular hl hU (hu.space t ht) (hu.flux t ht)).differentiable le_rfl
  rw [h.lowRate_eq t ht.le]
  refine he.tested hn hf (hu.space t ht) (hu.flux t ht) (smoothLowWeight_smooth _ _)
    (smoothLowWeight_compact _ hn) (smoothLowWeight_range _ _) (smoothLowWeight_support _ hn)
    (integrableOn_logTestDensity hu.smooth hu.pos ht (hu.divergence t ht) hJ _) hi hbound
    (roundMollify_positive hA hα hD hd hi (hb t ht.le)) ?_ hR
  rw [h.smooth_mass t ht.le]
  exact h.retained_pos hn a.gaussian_pos

/-- The complete particle reduction for both convergence rates. -/
theorem envelope_estimates (a : InitialBounds) (b : LandauBounds) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ {n : ℕ}, 0 < n → ∀ s : LocalizedFlow n, ClassicalInputs a b s.f →
      IsWeakKacSolution s.F → s.F 0 = s.reference 0 → KacEnvelope s.F →
      s.BoundedEntropyEstimates a.L₀ l U C c := by
  obtain ⟨l,hl,U,hU,hp⟩ := ClassicalInputs.profiles a b
  have hK := zero_lt_one.trans (energyThreshold_gt_one a.gaussian_pos)
  obtain ⟨C,c,hC,hc,he⟩ := estimate b.G b.H (energyThreshold a.L₀) l U hK hl hU
  refine ⟨l,hl,U,hU,C,hC,c,hc,?_⟩
  intro n hn s hu hF hi hw
  have hiE := hF.integrable_energy_of_gaussian hi hu.initial.pos hu.initial.mass
    (ae_of_all _ hu.initial.gaussian) (le_refl 0)
  have hd := hw.entropy_contraction hn hF hiE
  have hf := hp _ hu
  have h := core_of_compact hn hu hi hF hw hd hf
  refine boundedEntropyEstimates_of_compact hn hu hi hF hw hd hl hU hf ?_
  intro R hR T hT
  refine hw.entropy_drop hn hF hiE (smoothLowWeight_smooth _ _)
    (smoothLowWeight_compact _ hn) (smoothLowWeight_range _ _) le_rfl hT
    (lowRate_intervalIntegrable hn hu hi hF hw hd hl hU hf C c R T hT) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact lowRate_tested hn hu hw hl hU h he hR t ht

theorem bounded_estimates (a : InitialBounds) (b : LandauBounds) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ {n : ℕ}, 0 < n → ∀ s : LocalizedFlow n, ClassicalInputs a b s.f →
      IsWeakKacSolution s.F → s.F 0 = s.reference 0 → UniqueWeakKacFrom s.F →
      s.BoundedEntropyEstimates a.L₀ l U C c := by
  obtain ⟨l,hl,U,hU,C,hC,c,hc,he⟩ := envelope_estimates a b
  refine ⟨l,hl,U,hU,C,hC,c,hc,?_⟩
  intro n hn s hu hF hi hw
  exact he hn s hu hF hi (hw.gaussian hu.initial hi)

end FengWangKac.LocalizedFlow
