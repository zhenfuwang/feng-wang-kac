import FengWangKac.RelaxationTail

/-!
# Entropy production and convergence to the Maxwellian in Lemma 6.2

The two analytic inputs are the classical Landau entropy dissipation identity
and the lower bound cited from Carrapatoso, Desvillettes and He. Both use the
same concrete Coulomb quadratic form. The Gaussian error estimate, differential
inequality, relaxation and distance estimates are derived here.
-/

noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace

namespace FengWangKac

/-- Pair integrand in the dissipation of the entropy relative to the Maxwellian. -/
def landauDissipationDensity (f : Velocity → ℝ) (p : Velocity × Velocity) : ℝ :=
  let s := logGradient (fun v => f v / maxwellian v)
  let q := s p.1 - s p.2
  ⟪q, coulomb (p.1 - p.2) q⟫_ℝ * f p.1 * f p.2

/-- The factor 1/2 accounts for the two orders of a pair. -/
def landauEntropyDissipation (f : Velocity → ℝ) : ℝ :=
  (∫ p, landauDissipationDensity f p) / 2

theorem landauEntropyDissipation_nonneg {f : Velocity → ℝ} (hf : ∀ v, 0 ≤ f v) :
    0 ≤ landauEntropyDissipation f :=
  div_nonneg (integral_nonneg fun p =>
    mul_nonneg (mul_nonneg (coulomb_nonneg _ _) (hf p.1)) (hf p.2)) (by norm_num)

/-- Classical entropy identity for the one-particle solution. This assumption
requires the pair integral to be finite at every positive time. -/
def LandauEntropyIdentity (f : ℝ → Velocity → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Integrable (landauDissipationDensity (f t)) ∧
    HasDerivAt (fun s => velocityEntropy (f s) maxwellian) (-landauEntropyDissipation (f t)) t

/-- The cited coercive lower bound in Lemma 6.2, before estimating its three
tail terms. The constants are separate from those of the Gaussian profile. -/
def CarrapatosoBound (k C : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → k / R ^ 3 * (velocityEntropy f maxwellian - relaxationError C f R) ≤
    landauEntropyDissipation f

variable {l L k C : ℝ}

/-- The rate can be decreased to the lesser of the two exponents. When the
quantity in parentheses is negative we use nonnegativity of the dissipation. -/
theorem carrapatoso_gaussian_dissipation (hl : 0 < l) (hL : 0 < L)
    (hk : 0 < k) (hC : 0 ≤ C) :
    ∃ A > (0 : ℝ), ∃ d > (0 : ℝ), ∀ f : Velocity → ℝ, GaussianProfile l L f →
      CarrapatosoBound k C f → ∀ R : ℝ, 0 < R →
      d / R ^ 3 * (velocityEntropy f maxwellian - A * exp (-d * R ^ 2)) ≤
        landauEntropyDissipation f := by
  obtain ⟨A, hA, c, hc, he⟩ := relaxationError_bound hl hL hC
  let d := min k c
  have hd : 0 < d := lt_min hk hc
  refine ⟨A, hA, d, hd, ?_⟩
  intro f hf hbound R hR
  have herr : relaxationError C f R ≤ A * exp (-d * R ^ 2) :=
    (he f hf R hR).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg R))) hA.le)
  rcases le_total (velocityEntropy f maxwellian) (A * exp (-d * R ^ 2)) with hneg | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hneg)).trans
      (landauEntropyDissipation_nonneg (fun v => (hf.pos v).le))
  · exact (mul_le_mul (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
      (sub_le_sub_left herr _) (sub_nonneg.mpr hpos) (by positivity)).trans (hbound R hR)

/-- The one-particle differential estimate in Lemma 6.2 with constants
chosen uniformly before the solution. -/
theorem equilibriumRelaxation_of_carrapatoso (hl : 0 < l) (hL : 0 < L)
    (hk : 0 < k) (hC : 0 ≤ C) :
    ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ f : ℝ → Velocity → ℝ,
      (∀ t, 0 ≤ t → GaussianProfile l L (f t)) →
      (∀ᵐ v ∂volume, ContinuousOn (fun t => f t v) (Ici 0)) →
      LandauEntropyIdentity f →
      (∀ t, 0 < t → CarrapatosoBound k C (f t)) →
      EquilibriumRelaxation D d (fun t => velocityEntropy (f t) maxwellian) := by
  obtain ⟨A, _, d, hd, hD⟩ := carrapatoso_gaussian_dissipation hl hL hk hC
  obtain ⟨D, hp, hrelax⟩ := equilibriumRelaxation_of_gaussian (A := A) hl hL hd
  refine ⟨D, hp, d, hd, ?_⟩
  intro f hf hcont hi hc
  refine hrelax f (hf 0 le_rfl) (continuousOn_velocityEntropy hl hL hf hcont)
    (fun t ht => (hi t ht).2.differentiableAt) ?_
  intro t ht R hR
  rw [(hi t ht).2.deriv, neg_mul]
  exact neg_le_neg (hD (f t) (hf t ht.le) (hc t ht) R hR)

/-- The stretched exponential convergence to equilibrium in both entropy
and L¹, with constants uniform over the given Gaussian class. -/
theorem landau_relaxation_rates (hl : 0 < l) (hL : 0 < L) (hk : 0 < k) (hC : 0 ≤ C) :
    ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ f : ℝ → Velocity → ℝ,
      (∀ t, 0 ≤ t → GaussianProfile l L (f t)) →
      (∀ᵐ v ∂volume, ContinuousOn (fun t => f t v) (Ici 0)) →
      LandauEntropyIdentity f →
      (∀ t, 0 < t → CarrapatosoBound k C (f t)) →
      ∀ t : ℝ, 0 ≤ t →
        velocityEntropy (f t) maxwellian ≤ 2 * D * exp (-d * t ^ (2 / 5 : ℝ)) ∧
        velocityL1 (f t) maxwellian ≤ 2 * √D * exp (-(d / 2) * t ^ (2 / 5 : ℝ)) := by
  obtain ⟨D, hD, d, hd, hr⟩ := equilibriumRelaxation_of_carrapatoso hl hL hk hC
  obtain ⟨l', hl', L', hL', hM, hcommon⟩ := common_maxwellian_bounds hl hL
  refine ⟨D, hD, d, hd, ?_⟩
  intro f hf hc hi hb t ht
  have he := (hr f hf hc hi hb).bound hD.le hd t ht
  refine ⟨he, (velocity_pinsker hl' hL' (hcommon _ (hf t ht)) hM).trans ?_⟩
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, sq_sqrt hD.le, ← exp_nat_mul, Nat.cast_ofNat,
    show 2 * (-(d / 2) * t ^ (2 / 5 : ℝ)) = -d * t ^ (2 / 5 : ℝ) by ring]
  linarith only [he]

/-- The two-time comparison of Lemma 6.2 with the dissipation hypotheses
spelled out. No separate rate or Rényi estimate is assumed. -/
theorem maxwellian_entropy_comparison_of_carrapatoso (hl : 0 < l) (hL : 0 < L)
    (hk : 0 < k) (hC : 0 ≤ C) :
    ∃ B > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {N : ℕ}, 0 < N →
      ∀ (F : ℝ → Configuration N → ℝ) (f : ℝ → Velocity → ℝ),
      (∀ t, 0 ≤ t → GaussianProfile l L (f t)) →
      (∀ᵐ v ∂volume, ContinuousOn (fun t => f t v) (Ici 0)) →
      LandauEntropyIdentity f →
      (∀ t, 0 < t → CarrapatosoBound k C (f t)) →
      (∀ t, 0 ≤ t → EntropyPair (F t) (tensorDensity (f t))) →
      (∀ s t, 0 ≤ s → s ≤ t → MaxwellianEntropyContraction (F s) (F t)) →
      ∀ s t, 0 ≤ s → s ≤ t →
        normalizedEntropy (F t) (tensorDensity (f t)) ≤
          B * normalizedEntropy (F s) (tensorDensity (f s)) + B * exp (-b * s ^ (2 / 5 : ℝ)) := by
  obtain ⟨D, hD, d, hd, hr⟩ := equilibriumRelaxation_of_carrapatoso hl hL hk hC
  obtain ⟨B, hB, b, hb, hcomp⟩ := maxwellian_entropy_comparison hl hL hD.le hd
  refine ⟨B, hB, b, hb, ?_⟩
  intro N hN F f hf hcont hi hc hp hcontract
  exact hcomp hN F f hf hp hcontract (hr f hf hcont hi hc)

end FengWangKac
