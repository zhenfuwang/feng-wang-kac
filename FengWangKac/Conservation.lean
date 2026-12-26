import FengWangKac.ConservationLaw
import FengWangKac.Kernel
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Energy conservation for the Landau master equation

For the Kac generator of Section 1.2, the pair flux of any smooth function
of the total energy vanishes identically. The integrated weak equation
tested against compactly supported functions therefore suffices to justify
the conservation of the energy distribution used in Section 3.1.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {N : ℕ}

/-- Gradient in one particle variable, holding the other velocities fixed. -/
def particleGradient (φ : Configuration N → ℝ) (i : Fin N) (V : Configuration N) : Velocity :=
  gradient (fun v => φ (Function.update V i v)) (V i)

/-- Divergence in a single particle variable, in the standard coordinates of ℝ³. -/
def particleDivergence (X : Configuration N → Velocity) (i : Fin N)
    (V : Configuration N) : ℝ :=
  ∑ k : Fin 3, particleGradient (fun W => X W k) i V k

/-- Flux `a(vᵢ - vⱼ) (∇ᵢ - ∇ⱼ) φ` in divergence form. -/
def kacPairFlux (φ : Configuration N → ℝ) (i j : Fin N) (V : Configuration N) : Velocity :=
  coulomb (V i - V j) (particleGradient φ i V - particleGradient φ j V)

/-- The generator of the master equation, summed over unordered pairs.
Each pair uses the difference of the two particle divergences.
For general tests the expression is interpreted almost everywhere in the
weak equation. For energy tests the flux is zero even at coincidences. -/
def kacGenerator (φ : Configuration N → ℝ) (V : Configuration N) : ℝ :=
  (∑ i, ∑ j ∈ Ioi i,
    (particleDivergence (kacPairFlux φ i j) i V -
      particleDivergence (kacPairFlux φ i j) j V)) / N

theorem contDiff_energy : ContDiff ℝ ∞ (energy (N := N)) := by
  simp only [funext energy_eq]
  exact contDiff_const.add (ContDiff.sum fun i _ =>
    ContDiff.norm_sq ℝ (contDiff_apply ℝ Velocity i))

/-- Energy bounds each particle velocity and hence the configuration norm. -/
theorem norm_sq_le_energy (V : Configuration N) : ‖V‖ ^ 2 ≤ energy V := by
  have he : 0 ≤ energy V := (Nat.cast_nonneg _).trans (energy_ge_count V)
  apply (Real.le_sqrt (norm_nonneg _) he).mp
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg _) he).mpr
  rw [energy_eq]
  exact (single_le_sum (f := fun j => ‖V j‖ ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- A compactly supported function of the energy is an admissible spatial test. -/
theorem hasCompactSupport_comp_energy {ψ : ℝ → ℝ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (ψ ∘ energy (N := N)) := by
  obtain ⟨R, hR⟩ := IsCompact.bddAbove (show IsCompact (tsupport ψ) from hψ)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Configuration N) (√R)) ?_
  intro V hV
  have hVR : energy V ≤ R := hR (subset_tsupport ψ hV)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans
    ((norm_sq_le_energy V).trans hVR))).mpr ((norm_sq_le_energy V).trans hVR)

theorem energy_update (V : Configuration N) (i : Fin N) (v : Velocity) :
    energy (Function.update V i v) =
      (N + ∑ j ∈ univ.erase i, ‖V j‖ ^ 2) + ‖v‖ ^ 2 := by
  rw [energy_eq, ← sum_erase_add _ _ (mem_univ i), Function.update_self, ← add_assoc]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Chain rule in the particle variable for a function of total energy. -/
theorem particleGradient_comp_energy {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (i : Fin N) (V : Configuration N) :
    particleGradient (ψ ∘ energy) i V =
      (2 * deriv ψ (energy V)) • V i := by
  have he : HasFDerivAt (fun v => energy (Function.update V i v))
      (2 • innerSL ℝ (V i)) (V i) := by
    simp only [energy_update]
    exact (hasStrictFDerivAt_norm_sq (V i)).hasFDerivAt.const_add _
  have h := (hψ (energy V)).hasDerivAt.comp_hasFDerivAt_of_eq (V i) he
    (by rw [Function.update_eq_self])
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext v
  simp [two_smul]
  ring

/-- Radial degeneracy of the Coulomb kernel annihilates the energy flux
before any divergence is taken. -/
theorem kacPairFlux_comp_energy {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (i j : Fin N) :
    kacPairFlux (ψ ∘ energy) i j = 0 := by
  funext V
  rw [kacPairFlux, particleGradient_comp_energy hψ, particleGradient_comp_energy hψ,
    ← smul_sub]
  change coulomb (V i - V j) ((2 * deriv ψ (energy V)) • (V i - V j)) = 0
  have hc (z : Velocity) (a : ℝ) : coulomb z (a • z) = a • coulomb z z := by
    rw [coulomb, coulomb, real_inner_smul_right, mul_div_assoc, mul_smul,
      ← smul_sub, smul_comm]
  rw [hc, coulomb_radial, smul_zero]

theorem kacGenerator_comp_energy {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (V : Configuration N) : kacGenerator (ψ ∘ energy) V = 0 := by
  simp [kacGenerator, kacPairFlux_comp_energy hψ, particleDivergence, particleGradient,
    gradient_fun_const]

/-- Time-integrated weak form of the Kac master equation against spatial
tests in `C_c^∞`. The integrals of the generator must exist, including the
time integral. The density is required to be a probability density at
every nonnegative time. -/
structure IsWeakKacSolution (F : ℝ → Configuration N → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, 0 ≤ F t V
  mass : ∀ t, 0 ≤ t → (∫ V, F t V) = 1
  weak : ∀ φ : Configuration N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t : ℝ, 0 ≤ t →
      (∀ᵐ s ∂volume.restrict (Set.Icc 0 t), Integrable (fun V => kacGenerator φ V * F s V)) ∧
      IntervalIntegrable (fun s => ∫ V, kacGenerator φ V * F s V) volume 0 t ∧
      (∫ V, φ V * F t V) =
        (∫ V, φ V * F 0 V) + ∫ s in (0 : ℝ)..t, ∫ V, kacGenerator φ V * F s V

namespace IsWeakKacSolution

variable {F : ℝ → Configuration N → ℝ}

theorem integrable (h : IsWeakKacSolution F) {t : ℝ} (ht : 0 ≤ t) : Integrable (F t) :=
  Integrable.of_integral_ne_zero ((h.mass t ht).trans_ne one_ne_zero)

/-- Section 3.1 energy conservation follows from the weak equation, with
no stochastic representation or extra moment assumption. -/
theorem preservesEnergyLaw (h : IsWeakKacSolution F) {t : ℝ} (ht : 0 ≤ t) :
    PreservesEnergyLaw (F 0) (F t) := by
  apply preservesEnergyLaw_of_smooth_tests (h.integrable le_rfl) (h.nonneg 0 le_rfl)
    (h.integrable ht) (h.nonneg t ht)
  intro ψ hψ hk
  have heq := (h.weak (ψ ∘ energy) (hψ.comp contDiff_energy)
    (hasCompactSupport_comp_energy hk) t ht).2.2
  simpa only [kacGenerator_comp_energy (hψ.differentiable (by simp)), zero_mul,
    integral_zero, intervalIntegral.integral_zero, add_zero, Function.comp_apply] using heq

/-- The two tails of Lemma 3.2 for a weak solution with tensorized data. -/
theorem energy_tail (h : IsWeakKacSolution F) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 < L)
    {f : Velocity → ℝ} (hinit : F 0 = tensorDensity f)
    (hi : Integrable f) (hf : ∀ᵐ v ∂volume, 0 ≤ f v)
    (hg : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L)) :
    (∫ V in energyTail (energyThreshold L) N, F t V) ≤ exp (-2 * (N : ℝ)) ∧
    (∫ V in energyTail (energyThreshold L) N, energy V * F t V) ≤
      exp (-2 * (N : ℝ)) / energyTilt L := by
  apply energy_tail_of_gaussian hL hi hf hg (h.nonneg t ht) (h.integrable ht)
  rw [← hinit]
  exact h.preservesEnergyLaw ht

end IsWeakKacSolution

end FengWangKac
