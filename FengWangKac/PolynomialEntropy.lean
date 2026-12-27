import FengWangKac.PolynomialEntropyDissipation
import FengWangKac.MomentEntropyDecay

/-!
# Uniform moments under a polynomial pointwise bound

Linear growth of the hundredth moment gives quadratic decay of the
relative entropy. Linear growth of the moment of order 2k then yields
uniform control at order k. All constants are uniform over trajectories.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

theorem entropy_decay_of_polynomial_basic (H : ℝ) {P : ℝ} (hP : 0 < P)
    {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H →
      ∀ u, LocalLandauInputs a u →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ 100 * u t v) ∧
        (∫ v, bracket v ^ 100 * u t v) ≤ B * (1+t)) →
      ∀ t, 0 ≤ t → velocityEntropy (u t) maxwellian ≤ C / (1 + t)^2 := by
  obtain ⟨A,hA,ha⟩ := LocalLandauInputs.polynomial_cutoff_basic H hP
  obtain ⟨C,hC,hc⟩ := moment_entropy_decay (H + log maxwellianScale + 3/2) hA hB
  refine ⟨C,hC,?_⟩
  intro a heq u h hu hi
  have hm (t : ℝ) (ht : 0 < t) :=
    moment5_of_moment100 (h.positiveDensity t ht.le) (hi t ht.le).1
  exact hc (fun t => velocityEntropy (u t) maxwellian) (fun t => landauEntropyDissipation (u t))
    (fun t => ∫ v, bracket v ^ 5 * u t v) (fun t => ∫ v, bracket v ^ 100 * u t v)
    h.entropy_continuous (fun t ht => (h.entropy_identity t ht).2)
    (fun t ht => landauEntropyDissipation_nonneg (fun v => (h.pos t ht.le v).le))
    (h.initial.velocityEntropy_maxwellian.le.trans (by gcongr)) (fun t ht => (hm t ht).2.1)
    (fun t ht => (hm t ht).2.2) (fun t ht => (hi t ht.le).2)
    (fun t ht => ha (a := a) heq u h t ht (hu t ht.le) (hi t ht.le).1)

/-- The order and growth constants follow the convention for linear
moment estimates. The interpolation itself also works at lower orders
and uses only the given upper bound for the doubled moment. -/
theorem uniform_moment_of_polynomial_basic (H : ℝ) {P : ℝ} (hP : 0 < P)
    {k : ℕ} (_hk : 2 ≤ k) {B B' : ℝ} (hB : 0 < B) (_hB' : 0 < B') :
    ∃ M > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H →
      ∀ u, LocalLandauInputs a u →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ 100 * u t v) ∧
        (∫ v, bracket v ^ 100 * u t v) ≤ B * (1+t)) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ (2*k) * u t v) ∧
        (∫ v, bracket v ^ (2*k) * u t v) ≤ B' * (1+t)) →
      ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ k * u t v) ∧
        (∫ v, bracket v ^ k * u t v) ≤ M := by
  obtain ⟨D,_,hd⟩ := entropy_decay_of_polynomial_basic H hP hB
  obtain ⟨M,hM,hm⟩ := uniform_moment_of_relaxation k B' D
  refine ⟨M,hM,?_⟩
  intro a heq u h hu hi hj t ht
  obtain ⟨hx,hy⟩ := hj t ht
  exact hm t ht (u t) (h.positiveDensity t ht) (h.entropy_integrable t ht)
    (hd heq u h hu hi t ht) hx hy

theorem entropy_decay_of_polynomial (a : InitialBounds) {P : ℝ} (hP : 0 < P)
    {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ 100 * u t v) ∧
        (∫ v, bracket v ^ 100 * u t v) ≤ B * (1+t)) →
      ∀ t, 0 ≤ t → velocityEntropy (u t) maxwellian ≤ C / (1 + t)^2 := by
  obtain ⟨C,hC,h⟩ := entropy_decay_of_polynomial_basic a.H₀ hP hB
  exact ⟨C,hC,h (a := a) le_rfl⟩

theorem uniform_moment_of_polynomial (a : InitialBounds) {P : ℝ} (hP : 0 < P)
    {k : ℕ} (_hk : 2 ≤ k) {B B' : ℝ} (hB : 0 < B) (_hB' : 0 < B') :
    ∃ M > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ P * bracket v ^ 6) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ 100 * u t v) ∧
        (∫ v, bracket v ^ 100 * u t v) ≤ B * (1+t)) →
      (∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ (2*k) * u t v) ∧
        (∫ v, bracket v ^ (2*k) * u t v) ≤ B' * (1+t)) →
      ∀ t, 0 ≤ t → Integrable (fun v => bracket v ^ k * u t v) ∧
        (∫ v, bracket v ^ k * u t v) ≤ M := by
  obtain ⟨M,hM,h⟩ := uniform_moment_of_polynomial_basic a.H₀ hP _hk hB _hB'
  exact ⟨M,hM,h (a := a) le_rfl⟩

end FengWangKac
