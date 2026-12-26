import FengWangKac.RareEvent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Product change of reference and Rényi divergences

Lemma 6.1 of Feng and Wang, arXiv:2612.05077v1. We parameterize the Rényi
divergence of order `1 + r` by the positive increment `r`. Tilting the
one-particle density by the likelihood ratio, then tensorizing, gives
the change-of-reference inequality directly from a logarithm inequality.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {f g : Velocity → ℝ} {r : ℝ}

/-- A strictly positive probability density on velocity space. -/
structure PositiveDensity (f : Velocity → ℝ) : Prop where
  pos : ∀ v, 0 < f v
  mass : ∫ v, f v = 1

theorem PositiveDensity.integrable (h : PositiveDensity f) : Integrable f :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

/-- The unnormalized tilted density in the Rényi integral. -/
def renyiIntegrand (r : ℝ) (f g : Velocity → ℝ) (v : Velocity) : ℝ :=
  f v * exp (r * log (f v / g v))

def renyiMoment (r : ℝ) (f g : Velocity → ℝ) := ∫ v, renyiIntegrand r f g v

def renyiDivergence (r : ℝ) (f g : Velocity → ℝ) := log (renyiMoment r f g) / r

theorem renyiIntegrand_eq (hf : PositiveDensity f) (hg : PositiveDensity g) (v : Velocity) :
    renyiIntegrand r f g v = (f v) ^ (1 + r) * (g v) ^ (-r) := by
  rw [renyiIntegrand, log_div (hf.pos v).ne' (hg.pos v).ne',
    rpow_add (hf.pos v), rpow_one, rpow_def_of_pos (hf.pos v), rpow_def_of_pos (hg.pos v),
    mul_assoc, ← exp_add]
  ring_nf

theorem tensorDensity_renyiIntegrand (hf : PositiveDensity f) (hg : PositiveDensity g)
    (r : ℝ) (V : Configuration N) :
    tensorDensity (renyiIntegrand r f g) V =
      tensorDensity f V * exp (r * log (tensorDensity f V / tensorDensity g V)) := by
  simp only [tensorDensity, renyiIntegrand, Finset.prod_mul_distrib, ← exp_sum,
    ← Finset.mul_sum, ← Finset.prod_div_distrib]
  rw [log_prod _ _ (fun i _ => (div_pos (hf.pos (V i)) (hg.pos (V i))).ne')]

private theorem log_ratio_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hy.le
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne', sub_mul (y / x), div_mul_cancel₀ _ hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  linarith

theorem renyiMoment_one_le (hr : 0 < r) (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hi : Integrable (renyiIntegrand r f g)) : 1 ≤ renyiMoment r f g := by
  have h : (fun v => f v + r * (f v - g v)) ≤ᵐ[volume] renyiIntegrand r f g := by
    filter_upwards with v
    have h₁ := mul_le_mul_of_nonneg_left (log_ratio_lower (hf.pos v).le (hg.pos v)) hr.le
    have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (r * log (f v / g v))) (hf.pos v).le
    unfold renyiIntegrand
    linarith
  have hle := integral_mono_ae (hf.integrable.add ((hf.integrable.sub hg.integrable).const_mul r))
    hi h
  rw [integral_add' hf.integrable ((hf.integrable.sub hg.integrable).const_mul r),
    integral_const_mul, integral_sub' hf.integrable hg.integrable, hf.mass, hg.mass,
    sub_self, mul_zero, add_zero] at hle
  exact hle

theorem renyiDivergence_nonneg (hr : 0 < r) (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hi : Integrable (renyiIntegrand r f g)) : 0 ≤ renyiDivergence r f g :=
  div_nonneg (log_nonneg (renyiMoment_one_le hr hf hg hi)) hr.le

private theorem change_reference_pointwise {x y z I : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hz : 0 < z) (hI : 0 < I) (r : ℝ) (N : ℕ) :
    r * (x * log (x / z)) ≤ (1 + r) * (x * log (x / y)) +
      x * (N * log I - 1) + y * exp (r * log (y / z)) / I ^ N := by
  have h := log_ratio_lower hx
    (div_pos (mul_pos hy (exp_pos (r * log (y / z)))) (pow_pos hI N))
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_sub, zero_mul] at h
    simp only [zero_mul, mul_zero, zero_add]
    linarith
  rw [log_div hx.ne' (by positivity), log_div (mul_pos hy (exp_pos _)).ne' (pow_pos hI N).ne',
    log_mul hy.ne' (exp_pos _).ne', log_exp, log_pow, log_div hy.ne' hz.ne'] at h
  rw [log_div hx.ne' hz.ne', log_div hx.ne' hy.ne', log_div hy.ne' hz.ne']
  linarith

/-- Product change of reference. The estimate also proves that the target
entropy is integrable, using a lower bound by the difference of the densities. -/
theorem entropy_change_of_reference (hN : 0 < N) (hr : 0 < r)
    (hf : PositiveDensity f) (hg : PositiveDensity g) (hi : Integrable (renyiIntegrand r f g))
    (hF : EntropyPair F (tensorDensity f)) :
    EntropyPair F (tensorDensity g) ∧
    normalizedEntropy F (tensorDensity g) ≤
      (1 + 1 / r) * normalizedEntropy F (tensorDensity f) + renyiDivergence r f g := by
  let I := renyiMoment r f g
  let G : Configuration N → ℝ := tensorDensity g
  let T : Configuration N → ℝ := fun V => tensorDensity (renyiIntegrand r f g) V / I ^ N
  have hI : 0 < I := zero_lt_one.trans_le (renyiMoment_one_le hr hf hg hi)
  have mT : ∫ V, T V = 1 := by
    unfold T
    rw [integral_div, integral_tensorDensity]
    exact div_self (pow_pos hI N).ne'
  have iT := Integrable.of_integral_ne_zero (mT.trans_ne one_ne_zero)
  have iG : Integrable G := tensorDensity_integrable hg.integrable
  have posG : ∀ᵐ V ∂volume, 0 < G V := ae_of_all _ (tensorDensity_pos hg.pos)
  let A := (1 + r) • entropyDensity F (tensorDensity f)
  let B := fun V => F V * (N * log I - 1)
  have iA : Integrable A := hF.integrable.const_mul _
  have iB : Integrable B := hF.integrable_left.mul_const _
  have hu : (fun V => r * entropyDensity F G V) ≤ᵐ[volume] A + B + T := by
    filter_upwards [hF.nonneg, hF.pos, posG] with V hx hy hz
    simp only [Pi.add_apply, A, Pi.smul_apply, smul_eq_mul, B, T, tensorDensity_renyiIntegrand hf hg]
    exact change_reference_pointwise hx hy hz hI r N
  have hl : (fun V => r * (F V - G V)) ≤ᵐ[volume] fun V => r * entropyDensity F G V := by
    filter_upwards [hF.nonneg, posG] with V hx hz
    exact mul_le_mul_of_nonneg_left (log_ratio_lower hx hz) hr.le
  have hm : AEStronglyMeasurable (entropyDensity F G) volume :=
    (hF.integrable_left.aemeasurable.mul
      (hF.integrable_left.aemeasurable.div iG.aemeasurable).log).aestronglyMeasurable
  have ir := integrable_of_le_of_le (hm.const_mul r) hl hu
    ((hF.integrable_left.sub iG).const_mul r) ((iA.add iB).add iT)
  have iFG : Integrable (entropyDensity F G) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] using ir.const_mul r⁻¹
  refine ⟨⟨hF.nonneg, posG, hF.mass, tensorDensity_mass_one hg.mass, iFG⟩, ?_⟩
  have h := integral_mono_ae ir ((iA.add iB).add iT) hu
  rw [integral_const_mul, integral_add' (iA.add iB) iT, integral_add' iA iB, mT] at h
  unfold A B at h
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, integral_mul_const, hF.mass] at h
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  unfold G I at h
  unfold normalizedEntropy renyiDivergence
  field_simp
  linarith

/-- First inequality in Lemma 6.1. The equilibrium comparison uses two
independent positive increments for the two changes of reference. -/
theorem renyi_entropy_comparison {Fs Ft : Configuration N → ℝ} {fs ft M : Velocity → ℝ}
    {μ r₂ : ℝ} (hN : 0 < N) (hμ : 0 < μ) (hr₂ : 0 < r₂)
    (hfs : PositiveDensity fs) (hft : PositiveDensity ft) (hM : PositiveDensity M)
    (hi : Integrable (renyiIntegrand μ fs M)) (hj : Integrable (renyiIntegrand r₂ M ft))
    (hs : EntropyPair Fs (tensorDensity fs)) (ht : EntropyPair Ft (tensorDensity M))
    (hcontract : normalizedEntropy Ft (tensorDensity M) ≤ normalizedEntropy Fs (tensorDensity M)) :
    normalizedEntropy Ft (tensorDensity ft) ≤
      (1 + 1 / r₂) * (1 + 1 / μ) * normalizedEntropy Fs (tensorDensity fs) +
      (1 + 1 / r₂) * renyiDivergence μ fs M + renyiDivergence r₂ M ft := by
  have hs' := (entropy_change_of_reference hN hμ hfs hM hi hs).2
  have ht' := (entropy_change_of_reference hN hr₂ hM hft hj ht).2
  exact ht'.trans ((add_le_add (mul_le_mul_of_nonneg_left (hcontract.trans hs')
    (by positivity : (0 : ℝ) ≤ 1 + 1 / r₂)) le_rfl).trans_eq (by ring))

end FengWangKac
