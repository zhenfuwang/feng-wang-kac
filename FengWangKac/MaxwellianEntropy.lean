import FengWangKac.Initial
import FengWangKac.RenyiEquilibrium

/-!
# Initial value in the equilibrium relaxation estimate

Assumption 1.2 determines the initial relative entropy exactly. For the
time-uniform Gaussian profiles of Proposition 1.6 we also obtain an upper
bound independent of the particular profile. This second proof uses the
one-particle instance of change of reference in Lemma 6.1.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {f g : Velocity → ℝ} {l L : ℝ}

/-- With mass one and second moment three, the contribution of the
logarithm of the Gaussian is an explicit constant. -/
theorem InitialDensity.velocityEntropy_maxwellian {b : InitialBounds} (h : InitialDensity b f) :
    velocityEntropy f maxwellian = b.H₀ + log maxwellianScale + 3 / 2 := by
  have h₂ : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    Integrable.of_integral_ne_zero (h.energy.trans_ne (by norm_num))
  have hu : (fun v => f v * log (f v / maxwellian v)) =
      fun v => (f v * log (f v) + log maxwellianScale * f v) + (‖v‖ ^ 2 * f v) / 2 := by
    funext v
    rw [log_div (h.pos v).ne' (maxwellian_pos v).ne', log_maxwellian]
    ring
  have hi : Integrable (fun v => f v * log (f v) + log maxwellianScale * f v) :=
    h.entropy_int.add (h.integrable.const_mul _)
  rw [velocityEntropy, hu, integral_add hi (h₂.div_const 2),
    integral_add h.entropy_int (h.integrable.const_mul _),
    integral_const_mul, integral_div, h.mass, h.energy, h.entropy, mul_one]

theorem velocityEntropy_eq_one_particle (f g : Velocity → ℝ) :
    velocityEntropy f g = normalizedEntropy (N := 1) (tensorDensity f) (tensorDensity g) := by
  simpa [velocityEntropy, normalizedEntropy, entropyDensity, tensorDensity] using
    (integral_tensorDensity (N := 1) (fun v => f v * log (f v / g v))).symm

/-- For two densities with common Gaussian bounds, relative entropy is
bounded by the Rényi divergence at a uniform positive increment. -/
theorem velocityEntropy_le_renyi (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hg : GaussianProfile l L g) :
    velocityEntropy f g ≤ renyiDivergence (renyiIncrement l L) f g := by
  have h := (entropy_change_of_reference zero_lt_one (renyiIncrement_pos hl hL)
    hf.toPositiveDensity hg.toPositiveDensity (renyiIntegrable hl hL hf hg)
    (gaussian_entropy_pair 1 zero_lt_one hl hL hf hf)).2
  rwa [normalizedEntropy_self, mul_zero, zero_add, ← velocityEntropy_eq_one_particle] at h

/-- A positive upper bound for relative entropy depending only on two
common Gaussian constants. -/
def gaussianEntropyBound (l L : ℝ) : ℝ :=
  renyiGaussianBound l L (renyiIncrement l L) / renyiIncrement l L

theorem gaussianEntropyBound_pos (hl : 0 < l) (hL : 0 < L) :
    0 < gaussianEntropyBound l L :=
  div_pos (renyiGaussianBound_pos hl hL _) (renyiIncrement_pos hl hL)

theorem velocityEntropy_le_of_gaussian (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hg : GaussianProfile l L g) :
    velocityEntropy f g ≤ gaussianEntropyBound l L := by
  have hr := renyiIncrement_pos hl hL
  have hs : renyiIncrement l L * L ≤ l / 2 := by
    have h : renyiIncrement l L ≤ l / (4 * L) := min_le_right _ _
    linarith only [hl, (le_div_iff₀ (by positivity : 0 < 4 * L)).mp h]
  obtain ⟨hi, hb⟩ := renyiMoment_of_gaussian hl hL hr.le hs hf hg
  have hm := renyiMoment_one_le hr hf.toPositiveDensity hg.toPositiveDensity hi
  exact (velocityEntropy_le_renyi hl hL hf hg).trans
    (div_le_div_of_nonneg_right ((log_le_self (zero_le_one.trans hm)).trans hb) hr.le)

/-- The constant is chosen before the density. This applies in particular
to the time-zero input of Lemma 6.2. -/
theorem velocityEntropy_maxwellian_bound (hl : 0 < l) (hL : 0 < L) :
    ∃ D > (0 : ℝ), ∀ f, GaussianProfile l L f → velocityEntropy f maxwellian ≤ D := by
  obtain ⟨l', hl', L', hL', hM, hcommon⟩ := common_maxwellian_bounds hl hL
  exact ⟨gaussianEntropyBound l' L', gaussianEntropyBound_pos hl' hL',
    fun f hf => velocityEntropy_le_of_gaussian hl' hL' (hcommon f hf) hM⟩

/-- Absorb the initial entropy into the same prefactor as the error term
in the one-particle differential inequality. The time regularity and
differential inequality remain analytic inputs. -/
theorem equilibriumRelaxation_of_gaussian {A c : ℝ} (hl : 0 < l) (hL : 0 < L) (hc : 0 < c) :
    ∃ D > (0 : ℝ), ∀ f : ℝ → Velocity → ℝ,
      GaussianProfile l L (f 0) →
      let g := fun t => velocityEntropy (f t) maxwellian
      ContinuousOn g (Ici 0) →
      (∀ t, 0 < t → DifferentiableAt ℝ g t) →
      (∀ t, 0 < t → ∀ R : ℝ, 0 < R →
        deriv g t ≤ -(c / R ^ 3) * (g t - A * exp (-c * R ^ 2))) →
      EquilibriumRelaxation D c g := by
  obtain ⟨B, hB, hb⟩ := velocityEntropy_maxwellian_bound hl hL
  refine ⟨max B A, hB.trans_le (le_max_left _ _), ?_⟩
  intro f hf g hcont hdiff hdecay
  refine ⟨(hb _ hf).trans (le_max_left _ _), hcont, hdiff, ?_⟩
  intro t ht R hR
  exact (hdecay t ht R hR).trans (mul_le_mul_of_nonpos_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right B A) (exp_pos _).le) _)
    (neg_nonpos.mpr (by positivity)))

/-- A single integrable majorant for the absolute value of the equilibrium
entropy integrand, valid for every density in the Gaussian class. -/
theorem equilibrium_entropy_majorant (hl : 0 < l) (hL : 0 < L) :
    ∃ B : Velocity → ℝ, Integrable B ∧
      ∀ f, GaussianProfile l L f → ∀ᵐ v ∂volume, |f v * log (f v / maxwellian v)| ≤ B v := by
  let A := L * exp (l * (log L + log maxwellianScale)) / l
  have hA : 0 < A := by unfold A; positivity
  have he := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Velocity)
    (by positivity : (0 : ℝ) < l / 2)
  have hi : Integrable (fun v : Velocity => exp (-(l / 2) * ‖v‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (he.trans_ne (by positivity))
  have hM := Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)
  refine ⟨fun v => maxwellian v + A * exp (-(l / 2) * ‖v‖ ^ 2),
    hM.add (hi.const_mul _), ?_⟩
  intro f hf
  filter_upwards [hf.upper] with v hu
  have hx := hf.pos v
  have hy := maxwellian_pos v
  apply abs_le.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [log_div hy.ne' hx.ne', sub_mul (maxwellian v / f v), div_mul_cancel₀ _ hx.ne'] at h
    rw [log_div hx.ne' hy.ne']
    linarith only [h, hx, mul_nonneg hA.le (exp_pos (-(l / 2) * ‖v‖ ^ 2)).le]
  · have hlog : log (f v / maxwellian v) ≤ log L + log maxwellianScale + ‖v‖ ^ 2 / 2 := by
      have hf' := log_le_log hx hu
      rw [log_mul hL.ne' (exp_pos _).ne', log_exp] at hf'
      rw [log_div hx.ne' hy.ne', log_maxwellian]
      linarith only [hf', mul_nonneg hl.le (sq_nonneg ‖v‖)]
    refine le_trans ?_ (le_add_of_nonneg_left hy.le)
    apply (mul_le_mul_iff_right₀ hl).mp
    calc
      l * (f v * log (f v / maxwellian v)) ≤ f v * exp (l * log (f v / maxwellian v)) := by
        rw [mul_left_comm]
        have hlex := add_one_le_exp (l * log (f v / maxwellian v))
        exact mul_le_mul_of_nonneg_left (by linarith only [hlex]) hx.le
      _ ≤ L * exp (-l * ‖v‖ ^ 2) * exp (l * (log L + log maxwellianScale + ‖v‖ ^ 2 / 2)) :=
        mul_le_mul hu (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hl.le))
          (exp_pos _).le (by positivity)
      _ = l * (A * exp (-(l / 2) * ‖v‖ ^ 2)) := by
        unfold A
        rw [← mul_assoc l, mul_div_cancel₀ _ hl.ne', mul_assoc, mul_assoc, ← exp_add, ← exp_add]
        ring_nf

/-- Time continuity of the equilibrium entropy follows from almost-everywhere
time continuity of the density and the uniform Gaussian bounds. -/
theorem continuousOn_velocityEntropy {u : ℝ → Velocity → ℝ} (hl : 0 < l) (hL : 0 < L)
    (hu : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (ht : ∀ᵐ v ∂volume, ContinuousOn (fun t => u t v) (Ici 0)) :
    ContinuousOn (fun t => velocityEntropy (u t) maxwellian) (Ici 0) := by
  obtain ⟨B, hB, hb⟩ := equilibrium_entropy_majorant hl hL
  have hM := Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)
  refine continuousOn_of_dominated
    (F := fun t v => u t v * log (u t v / maxwellian v)) ?_ ?_ hB ?_
  · intro t hs
    have h := (hu t hs).integrable.aemeasurable
    exact (h.mul (h.div hM.aemeasurable).log).aestronglyMeasurable
  · intro t hs
    simpa only [Real.norm_eq_abs] using hb _ (hu t hs)
  · filter_upwards [ht] with v hv
    exact hv.mul ((hv.div_const _).log fun t h =>
      (div_pos ((hu t h).pos v) (maxwellian_pos v)).ne')

end FengWangKac
