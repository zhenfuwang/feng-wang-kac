import FengWangKac.RenyiGaussian
import FengWangKac.UniformTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Entropy comparison through relaxation to equilibrium

Lemma 6.2 of Feng and Wang, arXiv:2612.05077v1. The initial and differential
estimates for the one-particle equilibrium entropy are analytic inputs.
An integrating factor and the radius optimization give its decay. The
change-of-reference and interpolation theorems then compare two times for
the full particle entropy.
-/

noncomputable section
open Real MeasureTheory Set

namespace FengWangKac

variable {l L A c : ℝ}

/-- The one-particle relative entropy in the comparison with equilibrium. -/
def velocityEntropy (f M : Velocity → ℝ) : ℝ := ∫ v, f v * log (f v / M v)

/-- The differential inequality obtained from the entropy dissipation
lower bound. The coefficient of the Gaussian error is written as `c * A`. -/
structure EquilibriumRelaxation (A c : ℝ) (g : ℝ → ℝ) : Prop where
  initial : g 0 ≤ A
  continuous : ContinuousOn g (Ici 0)
  differentiable : ∀ t, 0 < t → DifferentiableAt ℝ g t
  decay : ∀ t, 0 < t → ∀ R : ℝ, 0 < R →
    deriv g t ≤ -(c / R ^ 3) * (g t - A * exp (-c * R ^ 2))

theorem EquilibriumRelaxation.two_scale {g : ℝ → ℝ} (h : EquilibriumRelaxation A c g)
    (hA : 0 ≤ A) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : 0 < R) :
    g t ≤ A * exp (-c * (t / R ^ 3)) + A * exp (-c * R ^ 2) := by
  let a := c / R ^ 3
  let b := A * exp (-c * R ^ 2)
  let u (x : ℝ) := exp (a * x) * (g x - b)
  have hu : AntitoneOn u (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => exp (a * x) * a * (g x - b) + exp (a * x) * deriv g x)
      (convex_Ici _)
    · exact (continuous_const.mul continuous_id').rexp.continuousOn.mul
        (h.continuous.sub continuousOn_const)
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun y => a * y) a x := by
        simpa using (hasDerivAt_id' x).const_mul a
      exact (hd.exp.mul ((h.differentiable x hx).hasDerivAt.sub_const b)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd : deriv g x ≤ -a * (g x - b) := h.decay x hx R hR
      linarith only [mul_le_mul_of_nonneg_left hd (exp_pos (a * x)).le]
  have hm := hu (left_mem_Ici : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [u, mul_zero, exp_zero, one_mul] at hm
  have hb : 0 ≤ b := mul_nonneg hA (exp_pos _).le
  have hh : exp (a * t) * (g t - b) ≤ A := hm.trans ((sub_le_self _ hb).trans h.initial)
  have h' := (le_div_iff₀ (exp_pos (a * t))).mpr ((mul_comm _ _).trans_le hh)
  rw [div_eq_mul_inv, ← exp_neg] at h'
  rw [show -c * (t / R ^ 3) = -(a * t) by unfold a; ring]
  exact (sub_le_iff_le_add).mp h'

theorem EquilibriumRelaxation.bound {g : ℝ → ℝ} (h : EquilibriumRelaxation A c g)
    (hA : 0 ≤ A) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    g t ≤ 2 * A * exp (-c * t ^ (2 / 5 : ℝ)) :=
  maxwellianRelaxationBound hA hc ht (h.two_scale hA t ht)

/-- The constants are uniform over all particle counts, trajectories and
equilibria with the given Gaussian and relaxation constants. -/
theorem entropy_comparison_of_relaxation (hl : 0 < l) (hL : 0 < L)
    (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {N : ℕ}, 0 < N →
      ∀ (F : ℝ → Configuration N → ℝ) (f : ℝ → Velocity → ℝ) (M : Velocity → ℝ),
      GaussianProfile l L M →
      (∀ t, 0 ≤ t → GaussianProfile l L (f t)) →
      (∀ t, 0 ≤ t → EntropyPair (F t) (tensorDensity (f t))) →
      (∀ s t, 0 ≤ s → s ≤ t →
        normalizedEntropy (F t) (tensorDensity M) ≤ normalizedEntropy (F s) (tensorDensity M)) →
      EquilibriumRelaxation A c (fun t => velocityEntropy (f t) M) →
      (∀ t, 0 ≤ t → velocityL1 (f t) M ≤ √(2 * velocityEntropy (f t) M)) →
      ∀ s t, 0 ≤ s → s ≤ t →
        normalizedEntropy (F t) (tensorDensity (f t)) ≤
          B * normalizedEntropy (F s) (tensorDensity (f s)) + B * exp (-b * s ^ (2 / 5 : ℝ)) := by
  let r := renyiIncrement l L
  let a := 1 + 1 / r
  let K := renyiPowerConstant l L * (√(2 * (2 * A))) ^ (1 / 2 : ℝ)
  have hr : 0 < r := renyiIncrement_pos hl hL
  have ha : 0 < a := by unfold a; positivity
  have hpow := renyiPowerConstant_pos hl hL
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨max (a * a) ((a + 1) * K), lt_of_lt_of_le (mul_pos ha ha) (le_max_left _ _),
    c * (1 / 2) / 2, by positivity, ?_⟩
  intro N hN F f M hM hf hF hcontract hrelax hpinsker s t hs hst
  have hto (u : ℝ) (hu : 0 ≤ u) := entropy_change_of_reference hN hr
    (hf u hu).toPositiveDensity hM.toPositiveDensity (renyiIntegrable hl hL (hf u hu) hM) (hF u hu)
  apply entropyComparisonOfRenyiDecay
    (H := fun u => normalizedEntropy (F u) (tensorDensity (f u)))
    (M := fun u => normalizedEntropy (F u) (tensorDensity M))
    (P := fun u => renyiDivergence r (f u) M) (Q := fun u => renyiDivergence r M (f u))
    (B := a) ha.le hK (by positivity)
    (fun u hu => (hF u hu).entropy_nonneg) _ _ (fun u hu => (hto u hu).2) _
    hcontract _ s t hs hst
  · intro u hu
    exact renyiDivergence_nonneg hr (hf u hu).toPositiveDensity hM.toPositiveDensity
      (renyiIntegrable hl hL (hf u hu) hM)
  · intro u hu
    exact renyiDivergence_nonneg hr hM.toPositiveDensity (hf u hu).toPositiveDensity
      (renyiIntegrable hl hL hM (hf u hu))
  · intro u hu
    exact (entropy_change_of_reference hN hr hM.toPositiveDensity (hf u hu).toPositiveDensity
      (renyiIntegrable hl hL hM (hf u hu)) (hto u hu).1).2
  · intro u hu
    exact renyiDecayOfRelaxation (by positivity) hpow.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (velocityL1_nonneg (f u) M) (hrelax.bound hA hc u hu) (hpinsker u hu)
      (renyi_power_bound hl hL (hf u hu) hM)

end FengWangKac
