import FengWangKac.KacFisherPropagationProduct
import FengWangKac.KacFisherPropagationCompactTime
import FengWangKac.KacTestRegularity
import Mathlib.Order.Filter.Curry

/-!
# A common refinement for all energy balls

The ultrafilter first refines time at fixed regularization and radius,
then removes the regularization and finally exhausts configuration
space. Every compactly supported test and its generator are eventually
contained in a region where one energy multiplier is identically one.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

abbrev Level := ℕ × ℕ × ℕ

def refinementFilter : Filter Level := atTop.curry (atTop.curry atTop)

instance : NeBot refinementFilter := by
  refine ⟨fun h => ?_⟩
  have hh : ∀ᶠ _ in refinementFilter, False := by rw [h]; simp
  obtain ⟨r,hr⟩ := (eventually_curry_iff.mp hh).exists
  obtain ⟨n,hn⟩ := (eventually_curry_iff.mp hr).exists
  exact hn.exists.choose_spec

def stages := Ultrafilter.of refinementFilter

theorem all_stages {p : Level → Prop}
    (h : ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, p (r,n,m)) :
    ∀ᶠ j in stages, p j := (Ultrafilter.of_le refinementFilter) h

def stepSize (j : Level) := scale j.2.2

theorem size_pos (j : Level) : 0 < stepSize j := scale_pos _

theorem size_limit : Tendsto stepSize stages (𝓝 0) := by
  apply tendsto_def.mpr
  intro S hS
  exact all_stages (Eventually.of_forall fun _ => Eventually.of_forall fun _ => scale_limit hS)

def frameIndex (j : Level) (t : ℝ) := Time.index (stepSize j) t

theorem frameIndex_le (j : Level) {t : ℝ} (ht : 0 ≤ t) :
    (frameIndex j t : ℝ) * stepSize j ≤ t := Time.index_le (size_pos j) ht

variable {N : ℕ} {F φ : Configuration N → ℝ} {D : Set (Configuration N)}

theorem weight_on_compact (hD : IsCompact D) :
    ∃ W : Configuration N → ℝ, AllWeights W ∧ Symmetric W ∧ (∀ V, W V ≤ 1) ∧ ∀ V ∈ D, W V = 1 := by
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn contDiff_energy.continuous.continuousOn
  let ψ : ContDiffBump (0 : ℝ) := ⟨|B|+1,|B|+2,by positivity,by linarith⟩
  refine ⟨ψ ∘ energy,all_energy_weights ψ.contDiff ψ.hasCompactSupport (fun _ _ => ψ.nonneg),
    fun σ V => congrArg ψ (energy_symmetric N σ V),fun _ => ψ.le_one,fun V hV => ?_⟩
  exact ψ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact ((hB _ hV).trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)))

theorem exhaust [NeZero N] (hD : IsCompact D) :
    ∀ᶠ r : ℕ in atTop, D ⊆ lowEnergy r N := by
  obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn contDiff_energy.continuous.continuousOn
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  filter_upwards [eventually_ge_atTop (⌈B⌉₊)] with r hr V hV
  have he : 0 ≤ energy V := (Nat.cast_nonneg N).trans (energy_ge_count V)
  have h := hB V hV
  rw [Real.norm_of_nonneg he] at h
  exact ((h.trans (Nat.le_ceil B)).trans (Nat.cast_le.mpr hr)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hn)

def Orbit (F : Configuration N → ℝ) (P : Level → ℕ → Configuration N → ℝ) :=
  ∀ r : ℕ, Refinement (lowEnergy r N) F (fun n m => P (r,n,m))

theorem orbit_exists (hN : 0 < N) {a : InitialBounds} {f : Velocity → ℝ}
    (hf : InitialDensity a f) : ∃ P : Level → ℕ → Configuration N → ℝ, Orbit (tensorDensity f) P := by
  choose P hp using fun r : ℕ => product_refinement hN hf r
  exact ⟨fun j => P j.1 j.2.1 j.2.2,hp⟩

namespace Orbit

variable {P : Level → ℕ → Configuration N → ℝ}

theorem smooth (p : Orbit F P) (j : Level) (k : ℕ) : ContDiff ℝ ∞ (P j k) :=
  (p j.1 j.2.1 j.2.2).smooth k

theorem positive (p : Orbit F P) (j : Level) (k : ℕ) : ∀ V, 0 < P j k V :=
  ((p j.1 j.2.1 j.2.2).state k).2.1

theorem symmetric (p : Orbit F P) (j : Level) (k : ℕ) : Symmetric (P j k) :=
  ((p j.1 j.2.1 j.2.2).state k).2.2

theorem increment [NeZero N] (p : Orbit F P) (hf : Continuous F) {M ε : ℝ} (hM : 0 ≤ M)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hε : 0 < ε) :
    ∀ᶠ j in stages, ∀ k : ℕ, (k:ℝ) * stepSize j ≤ M →
      |(∫ V, φ V * P j (k+1) V) - (∫ V, φ V * P j k V) -
        stepSize j * (∫ V, kacGenerator φ V * P j k V)| ≤ stepSize j * ε := by
  obtain ⟨W,hw,_,_,ho⟩ := weight_on_compact hk.isCompact
  have ht (g : Configuration N → ℝ) : observe φ W g = ∫ V, φ V * g V := by
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    by_cases h : φ V = 0
    · simp [h]
    simp only [ho V (subset_tsupport _ h),one_mul]
  have hg (g : Configuration N → ℝ) : observe (kacGenerator φ) W g = ∫ V, kacGenerator φ V * g V := by
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    by_cases h : V ∈ tsupport φ
    · simp only [ho V h,one_mul]
    simp [kacGenerator_zero_outside h]
  apply all_stages
  filter_upwards [exhaust hw.2.1.isCompact] with r hr
  have hball : ∀ V ∈ lowEnergy r N, ∀ U, energy U = energy V → U ∈ lowEnergy r N := by
    intro V hV U hU
    exact (show energy U ≤ r * (N:ℝ) by rw [hU]; exact hV)
  have hi := (p r).increment hw ((subset_tsupport _).trans hr) hball
    (lowEnergy_isCompact r N) hf hM hφ hk hε
  simp_rw [ht,hg] at hi
  exact hi

end Orbit
end FengWangKac.KacFisherPropagation
