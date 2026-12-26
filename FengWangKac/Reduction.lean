import FengWangKac.WeakLocalization
import FengWangKac.KacEntropyDecay
import FengWangKac.Equilibrium
import FengWangKac.Exchangeable
import FengWangKac.BranchEntropy
import FengWangKac.Cutoff
import FengWangKac.FiniteTime
import FengWangKac.RenyiEquilibrium
import FengWangKac.Dissipation
import FengWangKac.EntropyEvolution

/-!
# Conditional reduction of Theorems 1.3 and 1.5

These statements are about the actual density integrals. They isolate the
analytical inputs that have yet to be derived from the two Landau equations.
The score is tested in the sense of distributions. The absolute entropy
inequality and the logarithmic test law enter separately.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

/-- Data at one particle count. The field P represents the weak relative score
of the low-energy branch. The defect is computed from the two laws. -/
structure LocalizedFlow (N : ℕ) where
  f : ℝ → Velocity → ℝ
  F : ℝ → Configuration N → ℝ
  P : ℝ → Configuration N → Configuration N

namespace LocalizedFlow

variable {N : ℕ} (s : LocalizedFlow N)

def reference (t : ℝ) : Configuration N → ℝ := tensorDensity (s.f t)
def retained (L : ℝ) : ℝ := cutoffMass (smoothCutoff L) (s.reference 0)
def low (L : ℝ) (t : ℝ) := localizedDensity (energyCutoff (smoothCutoff L)) (s.F t) (s.retained L)
def high (L : ℝ) (t : ℝ) := localizedDensity (1 - energyCutoff (smoothCutoff L)) (s.F t) (1 - s.retained L)
def fullEntropy (t : ℝ) := normalizedEntropy (s.F t) (s.reference t)
def lowEntropy (L : ℝ) (t : ℝ) := normalizedEntropy (s.low L t) (s.reference t)
def defect (L : ℝ) (t : ℝ) := integratedDefect (s.f t) (s.low L t)
def loss (L : ℝ) (t : ℝ) := dissipation (s.low L t) (s.P t)

/-- Uniqueness at the specified initial datum alone. -/
def UniqueFromInitial : Prop :=
  ∀ {G : ℝ → Configuration N → ℝ}, IsWeakKacSolution G →
    s.F 0 =ᵐ[volume] G 0 → ∀ t, 0 ≤ t → s.F t =ᵐ[volume] G t

/-- Either a common weak propagator, or uniqueness at the product
datum together with the H-theorem on the two required trajectories. -/
def ParticleControl (L : ℝ) : Prop :=
  WeakKacWellPosed N ∨ (s.UniqueFromInitial ∧ KacEntropyDecay s.F ∧ KacEntropyDecay (s.high L))

/-- Analytic inputs to the finite-time estimate. The initial upper bound
uses the paper's constant L. The time-uniform Gaussian constants are l and U.
The Maxwellian contraction can also be proved directly from entropy decay. -/
structure Core (L l U : ℝ) : Prop where
  product_initial : s.F 0 = s.reference 0
  profile : ∀ t, 0 ≤ t → GaussianProfile l U (s.f t)
  gaussian : ∀ᵐ v ∂volume, s.f 0 v ≤ L * exp (-‖v‖ ^ 2 / L)
  kac : IsWeakKacSolution s.F
  particles : s.ParticleControl L

/-- Additional analytical estimates for the entropy argument. -/
structure Estimates (L l U C c : ℝ) : Prop extends s.Core L l U where
  continuous : ∀ t, 0 ≤ t → Continuous (s.f t)
  spatial : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    SpatialEntropyData (s.low L t) (s.f t) (s.P t)
  absolute : AbsoluteEntropyLaw (s.low L) (fun t => absoluteScore (s.f t) (s.P t))
  test : LogTensorTestLaw (s.low L) s.f
  defect_bound : ∀ R, 0 < R → ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    s.defect L t ≤ s.loss L t + C * R * (s.lowEntropy L t + 1 / N) + C * exp (-c * R ^ 2)

variable {L l U C c : ℝ}

theorem Core.contract {s : LocalizedFlow N} (h : s.Core L l U)
    (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) : MaxwellianEntropyContraction (s.F r) (s.F t) :=
  by
    rcases h.particles with hw | ⟨_, hd, _⟩
    · exact h.kac.contracts hw r t hr hrt
    · have hf := h.profile 0 le_rfl
      exact hd.contracts h.kac (h.kac.integrable_energy_of_gaussian h.product_initial
        hf.pos hf.mass h.gaussian le_rfl) r t hr hrt

theorem Core.exchangeable {s : LocalizedFlow N} (h : s.Core L l U)
    (t : ℝ) (ht : 0 ≤ t) : ExchangeableDensity (s.F t) :=
  by
    apply h.kac.exchangeable_of_tensor _ h.product_initial ht
    rcases h.particles with hw | ⟨hu, _⟩
    · exact hw.unique h.kac
    · exact hu

theorem Core.branches {s : LocalizedFlow N} (h : s.Core L l U)
    (hN : 0 < N) (hL : 0 < L) :
    IsWeakKacSolution (s.low L) ∧ IsWeakKacSolution (s.high L) ∧
    (∀ t, Function.support (s.low L t) ⊆ lowEnergy (energyThreshold L) N) ∧
    (∀ t, Function.support (s.high L t) ⊆ energyTail (energyThreshold L) N) :=
  h.kac.smooth_branches hN hL h.product_initial
    (h.profile 0 le_rfl).pos (h.profile 0 le_rfl).mass h.gaussian

theorem Core.high_contract {s : LocalizedFlow N} (h : s.Core L l U)
    (hN : 0 < N) (hL : 0 < L) (t : ℝ) (ht : 0 ≤ t) :
    MaxwellianEntropyContraction (s.high L 0) (s.high L t) :=
  by
    have hh := (h.branches hN hL).2.1
    rcases h.particles with hw | ⟨_, _, hd⟩
    · exact hh.contracts hw 0 t le_rfl ht
    · have hf := h.profile 0 le_rfl
      have hi := h.kac.integrable_energy_of_gaussian h.product_initial hf.pos hf.mass
        h.gaussian le_rfl
      exact hd.contracts hh (integrable_energy_high L _ hi) 0 t le_rfl ht

theorem Core.energy_law {s : LocalizedFlow N} (h : s.Core L l U)
    (t : ℝ) (ht : 0 ≤ t) : PreservesEnergyLaw (s.reference 0) (s.F t) := by
  rw [← h.product_initial]
  exact h.kac.preservesEnergyLaw ht

/-- Start from the Gaussian product at zero, propagate finite entropy
against the stationary Maxwellian, then change reference at time t. -/
theorem Core.entropyPair {s : LocalizedFlow N} (h : s.Core L l U)
    (hN : 0 < N) (hl : 0 < l) (hU : 0 < U) (t : ℝ) (ht : 0 ≤ t) :
    EntropyPair (s.F t) (s.reference t) := by
  obtain ⟨l', hl', U', hU', hM, hcommon⟩ := common_maxwellian_bounds hl hU
  have h₀ : EntropyPair (s.F 0) (tensorDensity maxwellian) := by
    rw [h.product_initial]
    exact gaussian_entropy_pair N hN hl' hU' (hcommon _ (h.profile 0 le_rfl)) hM
  have hF : EntropyPair (s.F t) (tensorDensity maxwellian) :=
    ⟨h.kac.nonneg t ht, h₀.pos, h.kac.mass t ht, h₀.reference_mass,
      (h.contract 0 t le_rfl ht h₀.integrable).1⟩
  have hf := hcommon _ (h.profile t ht)
  exact (entropy_change_of_reference hN (renyiIncrement_pos hl' hU') hM.toPositiveDensity
    hf.toPositiveDensity (renyiIntegrable hl' hU' hM hf) hF).1

theorem Core.high_bound {s : LocalizedFlow N} (h : s.Core L l U)
    (hN : 0 < N) (hL : 0 < L) (hl : 0 < l) (hU : 0 < U) (t : ℝ) (ht : 0 ≤ t) :
    (1 - s.retained L) * normalizedEntropy (s.high L t) (s.reference t) ≤
      highEnergyConstant L l U * exp (-2 * (N : ℝ)) := by
  have h₀ := h.profile 0 le_rfl
  have hf := h.profile t ht
  have hc := h.high_contract hN hL t ht
  rw [high, h.product_initial] at hc
  exact FengWangKac.high_bound hN hL hl hU.le h₀.pos h₀.mass h.gaussian hf.pos hf.mass
    hf.lower (h.kac.nonneg t ht) (h.energy_law t ht) (smoothCutoff_measurable L)
    (smoothCutoff_range L) (smoothCutoff_one L) rfl hc

/-- Localizing a law of finite relative entropy preserves finite entropy.
This uses no entropy production or defect inequality. -/
theorem Core.lowPair {s : LocalizedFlow N} (h : s.Core L l U)
    (hN : 0 < N) (hL : 0 < L) (hl : 0 < l) (hU : 0 < U) (t : ℝ) (ht : 0 ≤ t) :
    EntropyPair (s.low L t) (s.reference t) := by
  have hf := h.profile 0 le_rfl
  have hp : 0 < s.retained L := cutoffMass_pos_of_gaussian hN hL
    (fun v => (hf.pos v).le) hf.mass h.gaussian
  have hlo := (h.branches hN hL).1
  have pair := h.entropyPair hN hl hU t ht
  refine ⟨hlo.nonneg t ht, pair.pos, hlo.mass t ht, pair.reference_mass,
    integrable_entropyDensity_localized hp (energyCutoff_smooth L).continuous.measurable
      ?_ (h.kac.integrable ht) pair.pos pair.integrable⟩
  exact ae_of_all _ fun V => (smoothCutoff_range L) _
    (div_nonneg ((Nat.cast_nonneg _).trans (energy_ge_count V)) (Nat.cast_nonneg _))

def rateConstant (L l U C c : ℝ) := finiteTimeConstant (highEnergyConstant L l U) 2 C c

theorem rateConstant_pos (hL : 0 < L) (l : ℝ) (hU : 0 < U) (C c : ℝ) :
    0 < rateConstant L l U C c :=
  finiteTimeConstant_pos (zero_le_two.trans (two_le_highEnergyConstant hL l hU.le)) zero_lt_two C c

theorem finiteTime (hN : 2 ≤ N) (hL : 0 < L) (hl : 0 < l) (hU : 0 < U)
    (hC : 0 ≤ C) (hc : 0 < c) (h : s.Estimates L l U C c) (T : ℝ) (hT : 0 ≤ T) :
    s.fullEntropy T ≤ rateConstant L l U C c / N *
      exp (rateConstant L l U C c * T * √(log N)) := by
  have hN' : 0 < N := by omega
  have hA := two_le_highEnergyConstant hL l hU.le
  have hpair := h.entropyPair hN' hl hU
  have hm (t : ℝ) (ht : 0 ≤ t) : (∫ V, s.reference t V) = 1 :=
    tensorDensity_mass_one ((h.profile t ht).mass)
  have href (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ V ∂volume, 0 < s.reference t V :=
    ae_of_all _ (tensorDensity_pos ((h.profile t ht).pos))
  have hp : 0 < s.retained L := cutoffMass_pos_of_gaussian (by omega : 0 < N) hL
    (fun v => ((h.profile 0 le_rfl).pos v).le) ((h.profile 0 le_rfl).mass) h.gaussian
  have hq : 0 < 1 - s.retained L :=
    discardedMass_pos (by omega : 0 < N) (tensorDensity_pos ((h.profile 0 le_rfl).pos))
      (hm 0 le_rfl) L
  have hmass (t : ℝ) (ht : 0 ≤ t) :
      (∫ V, energyCutoff (smoothCutoff L) V * s.F t V) = s.retained L :=
    (h.energy_law t ht).cutoffMass_eq
      (Integrable.of_integral_ne_zero ((hm 0 le_rfl).trans_ne one_ne_zero))
      (smoothCutoff_measurable L) (smoothCutoff_range L)
  have hχ : ∀ᵐ V : Configuration N ∂volume, energyCutoff (smoothCutoff L) V ∈ Icc (0 : ℝ) 1 :=
    ae_of_all _ fun V => (smoothCutoff_range L) _
      (div_nonneg ((Nat.cast_nonneg _).trans (energy_ge_count V)) (Nat.cast_nonneg _))
  have hχm := (energyCutoff_smooth (N := N) L).continuous.measurable
  have hlow := h.lowPair hN' hL hl hU
  have ilo (t : ℝ) (ht : 0 ≤ t) := (hlow t ht).integrable
  have ihi : Integrable (entropyDensity (s.high L T) (s.reference T)) := by
    refine integrable_entropyDensity_localized hq (measurable_const.sub hχm) ?_
      (h.kac.integrable hT) (href T hT) ((hpair T hT).integrable)
    filter_upwards [hχ] with V hV
    exact ⟨sub_nonneg.mpr hV.2, sub_le_self _ hV.1⟩
  obtain ⟨hlo, _, hs, _⟩ := h.branches hN' hL
  have hbalance := weak_entropy_evolution hlo hs (fun t ht => (h.profile t ht).pos)
    h.continuous ilo h.absolute h.test h.spatial
  apply finite_time_entropy_bound (H := s.fullEntropy) (L := s.lowEntropy L)
    (D := s.loss L) (V := s.defect L) hN hT (zero_le_two.trans hA) zero_lt_two hC hc
  · exact fun t ht => (hlow t ht.1).entropy_nonneg
  · unfold lowEntropy low
    rw [h.product_initial]
    apply (normalizedEntropy_localized_of_gaussian (N := N) (by omega) hL
      ((h.profile 0 le_rfl).pos) ((h.profile 0 le_rfl).mass) h.gaussian
      (smoothCutoff_measurable L) (smoothCutoff_range L) (smoothCutoff_one L)).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA (by positivity)) (exp_pos _).le
  · exact normalizedEntropy_branch_transfer hp hq (by ring)
      hχ (h.kac.nonneg T hT) (href T hT) (hmass T hT) (hm T hT)
      ((hpair T hT).integrable) (ilo T hT) ihi (h.high_bound hN' hL hl hU T hT)
  · exact (hbalance T hT).1
  · exact fun t ht => (hbalance t ht.1).2
  · exact fun R hR => ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (h.defect_bound R hR)

end LocalizedFlow
end FengWangKac
