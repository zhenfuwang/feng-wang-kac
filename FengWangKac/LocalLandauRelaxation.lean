import FengWangKac.LocalLandauDissipation
import FengWangKac.LocalLandauMoments
import FengWangKac.MomentEntropyDecay

/-!
# Uniform-in-time moments for bounded classical Landau solutions

The moment of order 100 grows at most linearly. Consequently the
fifth moment raised to the twentieth power also grows at most linearly.
Combining this with the cutoff inequality gives quadratic relaxation,
which in turn gives the uniform moment bound of Lemma 2.1.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

theorem entropy_decay_of_local (a : InitialBounds) {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      ∀ t, 0 ≤ t → velocityEntropy (u t) maxwellian ≤ C / (1 + t)^2 := by
  obtain ⟨A,hA,ha⟩ := LocalLandauInputs.entropy_cutoff hK
  obtain ⟨B,hB,hb⟩ := linear_moment_of_local a hK (by decide : 4 ≤ 100)
  obtain ⟨C,hC,hc⟩ := moment_entropy_decay (a.H₀ + log maxwellianScale + 3/2) hA hB
  refine ⟨C,hC,?_⟩
  intro u h hu
  have hi := hb u h hu
  have hm (t : ℝ) (ht : 0 < t) :=
    moment5_of_moment100 (h.positiveDensity t ht.le) (hi t ht.le).1
  exact hc (fun t => velocityEntropy (u t) maxwellian) (fun t => landauEntropyDissipation (u t))
    (fun t => ∫ v, bracket v ^ 5 * u t v) (fun t => ∫ v, bracket v ^ 100 * u t v)
    h.entropy_continuous (fun t ht => (h.entropy_identity t ht).2)
    (fun t ht => landauEntropyDissipation_nonneg (fun v => (h.pos t ht.le v).le))
    h.initial.velocityEntropy_maxwellian.le (fun t ht => (hm t ht).2.1)
    (fun t ht => (hm t ht).2.2) (fun t ht => (hi t ht.le).2)
    (fun t ht => ha h t ht (hu t ht.le) (hi t ht.le).1)

/-- The constants are uniform over all solutions, even if their local
Gaussian and flux bounds vary. -/
theorem uniform_moment_of_local (a : InitialBounds) {K : ℝ} (hK : 0 < K) (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) →
      ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ k * u t v) ∧
        (∫ v, bracket v ^ k * u t v) ≤ M := by
  obtain ⟨D,_,hd⟩ := entropy_decay_of_local a hK
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_local_decay (D := D) a hK (le_max_right k 2)
  refine ⟨M,hM,?_⟩
  intro u h hu t ht
  obtain ⟨hi,hb⟩ := hm u h hu (hd u h hu) t ht
  have he (v : Velocity) : bracket v ^ k * u t v ≤ bracket v ^ max k 2 * u t v :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) (le_max_left _ _))
      (h.pos t ht v).le
  have hc : Continuous bracket := by unfold bracket; fun_prop
  have hj : Integrable (fun v => bracket v ^ k * u t v) := by
    refine hi.mono' (((hc.pow k).mul (h.continuous t ht)).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (bracket_pos v).le _) (h.pos t ht v).le)]
    exact he v
  exact ⟨hj,(integral_mono hj hi he).trans hb⟩

end FengWangKac
