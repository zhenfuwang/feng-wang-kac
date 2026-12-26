import FengWangKac.FluxEnvelope
import FengWangKac.GaussianPoincareMoment
import FengWangKac.RenyiEquilibrium

/-!
# Uniform moments by interpolation with entropy relaxation

The first part of Lemma 2.1 uses two estimates from Carrapatoso et al. as
inputs. Linear growth of the moment of order `2 * k` is offset by quadratic
decay of relative entropy. The argument applies before a Gaussian upper or
lower bound on the evolving density is available.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

/-- One-particle Pinsker for finite entropy without Gaussian envelopes. -/
theorem velocity_pinsker_of_integrable {f M : Velocity → ℝ}
    (hf : PositiveDensity f) (hM : PositiveDensity M)
    (hi : Integrable (fun v => f v * log (f v / M v))) :
    velocityL1 f M ≤ √(2 * velocityEntropy f M) := by
  have hpair : EntropyPair (N := 1) (tensorDensity f) (tensorDensity M) := by
    refine ⟨ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le,
      ae_of_all _ (tensorDensity_pos hM.pos), tensorDensity_mass_one hf.mass,
      tensorDensity_mass_one hM.mass, ?_⟩
    refine (tensorDensity_integrable (N := 1) hi).congr (ae_of_all _ ?_)
    intro V
    simp [entropyDensity, tensorDensity]
  have heq (φ : Velocity → ℝ) : (∫ V : Configuration 1, φ (V 0)) = ∫ v, φ v := by
    simpa [tensorDensity] using integral_tensorDensity (N := 1) φ
  unfold velocityL1 velocityEntropy
  rw [← heq (fun v => |f v - M v|), ← heq (fun v => f v * log (f v / M v))]
  simpa [normalizedEntropy, entropyDensity, tensorDensity] using hpair.pinsker zero_lt_one

/-- Every natural power of the Japanese bracket is integrable against the Maxwellian. -/
theorem integrable_maxwellian_moment (k : ℕ) :
    Integrable (fun v => bracket v ^ k * maxwellian v) := by
  let r : ℝ := 4 * (k + 1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hb (v : Velocity) : bracket v ≤ r * exp (bracket v ^ 2 / r) := by
    have h₁ : bracket v ≤ bracket v ^ 2 := by nlinarith [bracket_ge_one v]
    exact h₁.trans ((div_le_iff₀' hr).mp (by linarith only [add_one_le_exp (bracket v ^ 2 / r)]))
  have hbk (v : Velocity) : bracket v ^ k ≤ r ^ k * exp (bracket v ^ 2 / 4) := by
    refine (pow_le_pow_left₀ (bracket_pos v).le (hb v) k).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg hr.le _)
    rw [← mul_div_assoc, div_le_iff₀ hr]
    unfold r
    linarith only [sq_nonneg (bracket v)]
  have hc : Continuous bracket := by unfold bracket; fun_prop
  refine ((gaussian_integrable_velocity (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    (r ^ k * maxwellianScale⁻¹ * exp (1 / 4))).mono'
    ((hc.pow k).mul continuous_maxwellian).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (bracket_pos v).le _) (maxwellian_pos v).le)]
  refine (mul_le_mul_of_nonneg_right (hbk v) (maxwellian_pos v).le).trans_eq ?_
  rw [maxwellian, mul_mul_mul_comm, ← exp_add, mul_assoc (r ^ k * maxwellianScale⁻¹),
    ← exp_add, bracket_sq]
  ring_nf

/-- Cauchy-Schwarz with density `g`, including integrability of the interpolated moment. -/
theorem moment_cauchy_schwarz (k : ℕ) {g : Velocity → ℝ}
    (hn : ∀ v, 0 ≤ g v) (i₀ : Integrable g)
    (i₂ : Integrable (fun v => bracket v ^ (2 * k) * g v)) :
    Integrable (fun v => bracket v ^ k * g v) ∧
      (∫ v, bracket v ^ k * g v) ≤ √((∫ v, g v) * ∫ v, bracket v ^ (2 * k) * g v) := by
  have hc : Continuous bracket := by unfold bracket; fun_prop
  have hm (v : Velocity) : bracket v ^ k * g v ≤ bracket v ^ (2 * k) * g v :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) (by omega)) (hn v)
  have i₁ : Integrable (fun v => bracket v ^ k * g v) := by
    refine i₂.mono' (((hc.pow k).aestronglyMeasurable).mul i₀.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (bracket_pos v).le _) (hn v))]
    exact hm v
  refine ⟨i₁, ?_⟩
  let b := ∫ v, bracket v ^ k * g v
  let c := ∫ v, bracket v ^ (2 * k) * g v
  by_cases hc' : 0 < c
  · apply Real.le_sqrt_of_sq_le
    have hp : 0 ≤ ∫ v, c ^ 2 * g v - 2 * c * b * (bracket v ^ k * g v) +
        b ^ 2 * (bracket v ^ (2 * k) * g v) := by
      apply integral_nonneg
      intro v
      simp only [Pi.zero_apply]
      rw [show 2 * k = k * 2 by omega, pow_mul]
      convert mul_nonneg (sq_nonneg (c - b * bracket v ^ k)) (hn v) using 1
      ring
    rw [integral_add ((i₀.const_mul _).sub' (i₁.const_mul _)) (i₂.const_mul _),
      integral_sub (i₀.const_mul _) (i₁.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul] at hp
    change 0 ≤ c ^ 2 * (∫ v, g v) - 2 * c * b * b + b ^ 2 * c at hp
    change b ^ 2 ≤ (∫ v, g v) * c
    apply le_of_mul_le_mul_left _ hc'
    linarith only [hp]
  · exact (integral_mono i₁ i₂ hm).trans ((le_of_not_gt hc').trans (Real.sqrt_nonneg _))

/-- At the entropy decay exponent two, the two time factors cancel in the
weighted distance to equilibrium. -/
theorem weighted_difference_of_relaxation (k : ℕ) {B D t : ℝ} {f : Velocity → ℝ}
    (ht : 0 ≤ t) (hf : PositiveDensity f)
    (hi : Integrable (fun v => f v * log (f v / maxwellian v)))
    (hd : velocityEntropy f maxwellian ≤ D / (1 + t) ^ 2)
    (i₂ : Integrable (fun v => bracket v ^ (2 * k) * f v))
    (hb : (∫ v, bracket v ^ (2 * k) * f v) ≤ B * (1 + t)) :
    Integrable (fun v => bracket v ^ k * |f v - maxwellian v|) ∧
      (∫ v, bracket v ^ k * |f v - maxwellian v|) ≤
        √(√(2 * |D|) * (|B| + ∫ v, bracket v ^ (2 * k) * maxwellian v)) := by
  let g := fun v => |f v - maxwellian v|
  have i₀ : Integrable g := (hf.integrable.sub' integrable_maxwellian).abs
  have ht' : 0 < 1 + t := by positivity
  have h₀ : (∫ v, g v) ≤ √(2 * |D|) / (1 + t) := by
    have hp := velocity_pinsker_of_integrable hf
      (show PositiveDensity maxwellian from ⟨maxwellian_pos, integral_maxwellian⟩) hi
    refine hp.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (hd.trans (div_le_div_of_nonneg_right (le_abs_self D) (sq_nonneg _)))
      zero_le_two)).trans_eq ?_)
    rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_sq ht'.le]
  have iM := integrable_maxwellian_moment (2 * k)
  have ig : Integrable (fun v => bracket v ^ (2 * k) * g v) := by
    refine (i₂.sub' iM).abs.congr (ae_of_all _ ?_)
    intro v
    simp only [g, ← mul_sub, abs_mul, abs_of_pos (pow_pos (bracket_pos v) (2 * k))]
  have h₂ : (∫ v, bracket v ^ (2 * k) * g v) ≤
      (|B| + ∫ v, bracket v ^ (2 * k) * maxwellian v) * (1 + t) := by
    refine (integral_mono ig (i₂.add'' iM) ?_).trans ?_
    · intro v
      dsimp only [g]
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (pow_pos (bracket_pos v) _).le
      simpa only [abs_of_pos (hf.pos v), abs_of_pos (maxwellian_pos v)]
        using abs_sub (f v) (maxwellian v)
    · rw [integral_add i₂ iM, add_mul]
      exact add_le_add (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht'.le))
        (le_mul_of_one_le_right (integral_nonneg fun v =>
          mul_nonneg (pow_pos (bracket_pos v) _).le (maxwellian_pos v).le) (by linarith))
  obtain ⟨ig₁, hg⟩ := moment_cauchy_schwarz k (g := g) (fun _ => abs_nonneg _) i₀ ig
  refine ⟨ig₁, hg.trans (Real.sqrt_le_sqrt ?_)⟩
  refine (mul_le_mul h₀ h₂ (integral_nonneg fun v =>
    mul_nonneg (pow_pos (bracket_pos v) _).le (abs_nonneg _)) (by positivity)).trans_eq ?_
  field_simp

/-- Lemma 2.1 (1) for an arbitrary natural moment. The constant is chosen
before the time and the density. Taking `k = 44` requires order 88 in the
linear moment estimate. -/
theorem uniform_moment_of_relaxation (k : ℕ) (B D : ℝ) :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → ∀ f : Velocity → ℝ, PositiveDensity f →
      Integrable (fun v => f v * log (f v / maxwellian v)) →
      velocityEntropy f maxwellian ≤ D / (1 + t) ^ 2 →
      Integrable (fun v => bracket v ^ (2 * k) * f v) →
      (∫ v, bracket v ^ (2 * k) * f v) ≤ B * (1 + t) →
      Integrable (fun v => bracket v ^ k * f v) ∧ (∫ v, bracket v ^ k * f v) ≤ C := by
  have hM : 0 ≤ ∫ v, bracket v ^ k * maxwellian v :=
    integral_nonneg fun v => mul_nonneg (pow_pos (bracket_pos v) _).le (maxwellian_pos v).le
  refine ⟨√(√(2 * |D|) * (|B| + ∫ v, bracket v ^ (2 * k) * maxwellian v)) +
    (∫ v, bracket v ^ k * maxwellian v) + 1, by positivity, ?_⟩
  intro t ht f hf hi hd i₂ hb
  obtain ⟨ig, hg⟩ := weighted_difference_of_relaxation k ht hf hi hd i₂ hb
  have i₁ := (moment_cauchy_schwarz k (fun v => (hf.pos v).le) hf.integrable i₂).1
  have iM := integrable_maxwellian_moment k
  refine ⟨i₁, (integral_mono i₁ (ig.add'' iM) ?_).trans ?_⟩
  · intro v
    dsimp only
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_abs_self _))
      (pow_pos (bracket_pos v) _).le
  · rw [integral_add ig iM]
    exact (add_le_add_right hg _).trans (le_add_of_nonneg_right zero_le_one)

end FengWangKac
