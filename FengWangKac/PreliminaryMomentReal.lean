import FengWangKac.MomentEntropyGrowth
import FengWangKac.PolynomialEntropy

/-!
# Uniform bracket moments of nonnegative real order

The input polynomial ceiling is used solely to bound entropy production
on a growing velocity ball. For fixed ceiling and moment order the
constants require just the initial entropy and Gaussian upper parameter.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

/-- Combining the two linear growth bounds with entropy decay. -/
theorem uniform_moment_of_ceiling_basic (H : ℝ) {L P : ℝ} (hL : 0 < L) (hP : 0 < P)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ M > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H → a.L₀ = L →
      ∀ u, LocalLandauInputs a u → (∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6) →
      ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ k * u t v) ∧
        (∫ v, bracket v ^ k * u t v) ≤ M := by
  obtain ⟨B,hB,hb⟩ := linear_moment_of_entropy_basic H hL (by decide : 4 ≤ 100)
  obtain ⟨B',hB',hb'⟩ := linear_moment_of_entropy_basic H hL (show 4 ≤ 2*k by omega)
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_polynomial_basic H hP hk hB hB'
  refine ⟨M,hM,?_⟩
  intro a ha he u h hp
  exact hm ha u h hp (hb ha he u h) (hb' ha he u h)

/-- Brackets are at least one, so a larger natural moment controls a real moment. -/
theorem bracket_moment_real_le_nat {f : Velocity → ℝ} {k : ℝ} {n : ℕ}
    (hf : AEStronglyMeasurable f volume) (hn : ∀ v, 0 ≤ f v)
    (hk : 0 ≤ k) (hkn : k ≤ (n : ℝ)) (hi : Integrable (fun v => bracket v ^ n * f v)) :
    Integrable (fun v => bracket v ^ k * f v) ∧
      (∫ v, bracket v ^ k * f v) ≤ ∫ v, bracket v ^ n * f v := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hpow : Continuous (fun v => bracket v ^ k) := hb.rpow_const fun _ => Or.inr hk
  have hle (v : Velocity) : bracket v ^ k * f v ≤ bracket v ^ n * f v := by
    apply mul_le_mul_of_nonneg_right _ (hn v)
    exact (Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) hkn).trans_eq
      (Real.rpow_natCast _ _)
  have hj : Integrable (fun v => bracket v ^ k * f v) := by
    refine hi.mono' (hpow.aestronglyMeasurable.mul hf) (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_pos v).le _) (hn v))]
    exact hle v
  exact ⟨hj,integral_mono hj hi hle⟩

/-- Lemma 2.1(1) for a polynomially bounded trajectory, for every nonnegative real order. -/
theorem uniform_moment_of_ceiling_real_basic (H : ℝ) {L P : ℝ} (hL : 0 < L) (hP : 0 < P)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ M > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H → a.L₀ = L →
      ∀ u, LocalLandauInputs a u → (∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6) →
      ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ k * u t v) ∧
        (∫ v, bracket v ^ k * u t v) ≤ M := by
  let n := max 2 ⌈k⌉₊
  have hkn : k ≤ (n : ℝ) := (Nat.le_ceil k).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_ceiling_basic H hL hP (show 2 ≤ n from le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro a ha he u h hp t ht
  obtain ⟨hi,hb⟩ := hm ha he u h hp t ht
  obtain ⟨hj,hle⟩ := bracket_moment_real_le_nat (h.continuous t ht).aestronglyMeasurable
    (fun v => (h.pos t ht v).le) hk hkn hi
  exact ⟨hj,hle.trans hb⟩

end FengWangKac
