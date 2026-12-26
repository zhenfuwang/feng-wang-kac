import FengWangKac.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential energy tails

Lemma 3.2 of Feng and Wang, arXiv:2612.05077v1, from the Gaussian
upper bound and energy conservation. Splitting the exponent in half absorbs
the energy weight and gives the same decay exponent for both tails.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {F : Configuration N → ℝ} {θ K M : ℝ}

theorem continuous_energy : Continuous (energy (N := N)) := by
  simp only [funext energy_eq]
  fun_prop

/-- The transition region of the energy cutoff begins above `(K - 1) N`. -/
def energyTail (K : ℝ) (N : ℕ) : Set (Configuration N) :=
  {V | (K - 1) * N < energy V}

theorem measurableSet_energyTail : MeasurableSet (energyTail K N) :=
  measurableSet_lt measurable_const continuous_energy.measurable

/-- Exponential tilting of the one-particle input. -/
def tiltedDensity (θ : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  exp (θ * bracket v ^ 2) * f v

theorem tensorDensity_tilted (θ : ℝ) (f : Velocity → ℝ) :
    tensorDensity (N := N) (tiltedDensity θ f) =
      fun V => exp (θ * energy V) * tensorDensity f V := by
  funext V
  simp only [tensorDensity, tiltedDensity, energy, Finset.mul_sum, exp_sum,
    Finset.prod_mul_distrib]

/-- Conservation of energy in law, expressed by testing against measurable
functions of the total energy that are integrable under the initial law. -/
def PreservesEnergyLaw (F₀ F : Configuration N → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun V => φ (energy V) * F₀ V) →
    Integrable (fun V => φ (energy V) * F V) ∧
    (∫ V, φ (energy V) * F V) = ∫ V, φ (energy V) * F₀ V

theorem PreservesEnergyLaw.refl (F : Configuration N → ℝ) : PreservesEnergyLaw F F :=
  fun _ _ h => ⟨h, rfl⟩

theorem PreservesEnergyLaw.exponential_moment
    (hlaw : PreservesEnergyLaw (tensorDensity f) F) (hi : Integrable (tiltedDensity θ f)) :
    Integrable (fun V => exp (θ * energy V) * F V) ∧
      (∫ V, exp (θ * energy V) * F V) = (∫ v, tiltedDensity θ f v) ^ N := by
  have h := tensorDensity_integrable (N := N) hi
  rw [tensorDensity_tilted] at h
  obtain ⟨hi', heq⟩ := hlaw (fun x => exp (θ * x))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable h
  refine ⟨hi', heq.trans ?_⟩
  rw [← tensorDensity_tilted, integral_tensorDensity]

private theorem moment_decay (hM : 0 ≤ M) (hK : M + 2 ≤ θ * (K - 1)) (N : ℕ) :
    exp (-(θ * ((K - 1) * N))) * M ^ N ≤ exp (-2 * (N : ℝ)) := by
  have hm : M ≤ exp M := by linarith only [add_one_le_exp M]
  calc
    _ ≤ exp (-(θ * ((K - 1) * N))) * exp M ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hm N) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) N)]

/-- Exponential Markov inequality for a weight dominated by the spare half
of the exponential moment. The proof also verifies integrability on the tail. -/
theorem energyTail_weighted_le
    (hθ : 0 < θ) (hM : 0 ≤ M) (hK : M + 2 ≤ θ * (K - 1))
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (iF : Integrable F)
    (hi : Integrable (fun V => exp (2 * θ * energy V) * F V))
    (hm : (∫ V, exp (2 * θ * energy V) * F V) = M ^ N)
    {φ : ℝ → ℝ} (hc : Continuous φ)
    (hφ : ∀ x : ℝ, 0 ≤ x → 0 ≤ φ x ∧ φ x ≤ exp (θ * x)) :
    (∫ V in energyTail K N, φ (energy V) * F V) ≤ exp (-2 * (N : ℝ)) := by
  let b := exp (-(θ * ((K - 1) * N)))
  let G (V : Configuration N) := b * (exp (2 * θ * energy V) * F V)
  have iG : Integrable G := hi.const_mul b
  have hG : 0 ≤ᵐ[volume] G := by
    filter_upwards [hF] with V hv
    exact mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le hv)
  have hbound : ∀ᵐ V ∂volume.restrict (energyTail K N),
      0 ≤ φ (energy V) * F V ∧ φ (energy V) * F V ≤ G V := by
    filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem measurableSet_energyTail] with V hv hV
    obtain ⟨hpos, hle⟩ := hφ (energy V) ((Nat.cast_nonneg N).trans (energy_ge_count V))
    refine ⟨mul_nonneg hpos hv, ?_⟩
    change (K - 1) * N < energy V at hV
    unfold G b
    rw [← mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_right (hle.trans (exp_le_exp.mpr ?_)) hv
    linarith only [mul_lt_mul_of_pos_left hV hθ]
  have iφ : IntegrableOn (fun V => φ (energy V) * F V) (energyTail K N) := by
    refine iG.integrableOn.mono'
      ((hc.comp continuous_energy).aestronglyMeasurable.mul iF.integrableOn.aestronglyMeasurable) ?_
    filter_upwards [hbound] with V hV
    rw [Real.norm_eq_abs, abs_of_nonneg hV.1]
    exact hV.2
  calc
    _ ≤ ∫ V in energyTail K N, G V :=
      integral_mono_ae iφ iG.integrableOn (hbound.mono fun _ hv => hv.2)
    _ ≤ ∫ V, G V := setIntegral_le_integral iG hG
    _ ≤ _ := by
      unfold G
      rw [integral_const_mul, hm]
      exact moment_decay hM hK N

/-- Both conclusions of the energy tail estimate for product data and for
any later density preserving their energy law. The weighted bound even drops
the factor `N`. One may take `K = 1 + (M + 2) / θ` with `M` the moment below. -/
theorem energy_tail_bounds
    (hθ : 0 < θ) (hf : ∀ᵐ v ∂volume, 0 ≤ f v)
    (hi : Integrable (tiltedDensity (2 * θ) f))
    (hK : (∫ v, tiltedDensity (2 * θ) f v) + 2 ≤ θ * (K - 1))
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (iF : Integrable F)
    (hlaw : PreservesEnergyLaw (tensorDensity f) F) :
    (∫ V in energyTail K N, F V) ≤ exp (-2 * (N : ℝ)) ∧
    (∫ V in energyTail K N, energy V * F V) ≤ exp (-2 * (N : ℝ)) / θ := by
  obtain ⟨hi', hm⟩ := hlaw.exponential_moment hi
  have hM : 0 ≤ ∫ v, tiltedDensity (2 * θ) f v := by
    apply integral_nonneg_of_ae
    filter_upwards [hf] with v hv
    exact mul_nonneg (exp_pos _).le hv
  constructor
  · simpa only [one_mul] using energyTail_weighted_le hθ hM hK hF iF hi' hm
      (φ := fun _ => 1) continuous_const
      (fun x hx => ⟨zero_le_one, one_le_exp (mul_nonneg hθ.le hx)⟩)
  · rw [le_div_iff₀' hθ, ← integral_const_mul]
    simp only [← mul_assoc]
    exact energyTail_weighted_le hθ hM hK hF iF hi' hm
      (φ := fun x => θ * x) (continuous_const.mul continuous_id)
      (fun x hx => ⟨mul_nonneg hθ.le hx, by linarith only [add_one_le_exp (θ * x)]⟩)

/-- The high-energy branch has mass `1 - p`, bounded by the probability
of the tail. The cutoff may take intermediate values in the transition region. -/
theorem energyCutoff_mass {ξ : ℝ → ℝ}
    (hN : 0 < N) (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (iF : Integrable F)
    (hmass : (∫ V, F V) = 1) (hc : Measurable ξ)
    (hξ : ∀ x, 0 ≤ x → ξ x ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ x, 0 ≤ x → x ≤ K - 1 → ξ x = 1) :
    (∫ V, (1 - energyCutoff ξ V) * F V) = 1 - (∫ V, energyCutoff ξ V * F V) ∧
      1 - (∫ V, energyCutoff ξ V * F V) ≤ ∫ V in energyTail K N, F V := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hE (V : Configuration N) : 0 ≤ energy V / N :=
    div_nonneg (hn.le.trans (energy_ge_count V)) hn.le
  have hm : Measurable (energyCutoff (N := N) ξ) :=
    hc.comp (continuous_energy.measurable.div_const _)
  have iχ : Integrable (fun V => energyCutoff ξ V * F V) := by
    refine iF.mono' (hm.aestronglyMeasurable.mul iF.aestronglyMeasurable) ?_
    filter_upwards [hF] with V hv
    obtain ⟨hx, hy⟩ := hξ _ (hE V)
    rw [energyCutoff, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx hv)]
    exact mul_le_of_le_one_left hv hy
  have hdiff := integral_sub iF iχ
  rw [hmass] at hdiff
  constructor
  · simpa only [sub_mul, one_mul] using hdiff
  · rw [← hdiff, ← integral_indicator measurableSet_energyTail]
    apply integral_mono_ae (iF.sub iχ) (iF.indicator measurableSet_energyTail)
    filter_upwards [hF] with V hv
    by_cases hV : V ∈ energyTail K N
    · rw [Set.indicator_of_mem hV]
      exact sub_le_self _ (mul_nonneg (hξ _ (hE V)).1 hv)
    · rw [Set.indicator_of_notMem hV]
      have hle : energy V ≤ (K - 1) * N := le_of_not_gt hV
      change F V - ξ (energy V / N) * F V ≤ 0
      rw [hone _ (hE V) ((div_le_iff₀ hn).2 hle), one_mul, sub_self]

/-- Half of the exponential tilt allowed by the Gaussian upper bound. -/
def energyTilt (L : ℝ) : ℝ := 1 / (4 * L)

/-- A one-particle moment bound depending only on the initial Gaussian constant. -/
def gaussianMomentBound (L : ℝ) : ℝ :=
  L * exp (2 * energyTilt L) *
    (π / (2 * energyTilt L)) ^ (Module.finrank ℝ Velocity / 2 : ℝ)

/-- The threshold is independent of time and particle count. -/
def energyThreshold (L : ℝ) : ℝ := 1 + (gaussianMomentBound L + 2) / energyTilt L

theorem energyThreshold_gt_one {L : ℝ} (hL : 0 < L) : 1 < energyThreshold L := by
  unfold energyThreshold gaussianMomentBound energyTilt
  exact lt_add_of_pos_right _ (by positivity)

theorem tiltedDensity_of_gaussian {L : ℝ} (hL : 0 < L) (i₀ : Integrable f)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v)
    (hgauss : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L)) :
    Integrable (tiltedDensity (2 * energyTilt L) f) ∧
    (∫ v, tiltedDensity (2 * energyTilt L) f v) ≤ gaussianMomentBound L := by
  let b := 2 * energyTilt L
  have hb : 0 < b := by unfold b energyTilt; positivity
  have heq := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Velocity) hb
  have hi : Integrable (fun v : Velocity => exp (-b * ‖v‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (heq.trans_ne (by positivity))
  have hbound : ∀ᵐ v ∂volume, 0 ≤ tiltedDensity b f v ∧
      tiltedDensity b f v ≤ L * exp b * exp (-b * ‖v‖ ^ 2) := by
    filter_upwards [hf, hgauss] with v hv hu
    refine ⟨mul_nonneg (exp_pos _).le hv, ?_⟩
    calc
      _ ≤ exp (b * bracket v ^ 2) * (L * exp (-‖v‖ ^ 2 / L)) :=
        mul_le_mul_of_nonneg_left hu (exp_pos _).le
      _ = _ := by
        rw [bracket_sq, mul_left_comm, mul_assoc L, ← exp_add, ← exp_add]
        unfold b energyTilt
        ring_nf
  have hcont : Continuous (fun v => exp (b * bracket v ^ 2)) := by
    simp only [bracket_sq]
    fun_prop
  have it : Integrable (tiltedDensity b f) := by
    refine (hi.const_mul (L * exp b)).mono'
      (hcont.aestronglyMeasurable.mul i₀.aestronglyMeasurable) ?_
    filter_upwards [hbound] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2
  refine ⟨it, (integral_mono_ae it (hi.const_mul (L * exp b))
    (hbound.mono fun _ hv => hv.2)).trans_eq ?_⟩
  rw [integral_const_mul, heq]
  rfl

/-- Lemma 3.2 for every law with the same energy distribution as the initial
tensor product. In the initial case use `PreservesEnergyLaw.refl`. -/
theorem energy_tail_of_gaussian {L : ℝ} (hL : 0 < L) (i₀ : Integrable f)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v)
    (hgauss : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (iF : Integrable F)
    (hlaw : PreservesEnergyLaw (tensorDensity f) F) :
    (∫ V in energyTail (energyThreshold L) N, F V) ≤ exp (-2 * (N : ℝ)) ∧
    (∫ V in energyTail (energyThreshold L) N, energy V * F V) ≤
      exp (-2 * (N : ℝ)) / energyTilt L := by
  have hθ : 0 < energyTilt L := by unfold energyTilt; positivity
  obtain ⟨hi, hM⟩ := tiltedDensity_of_gaussian hL i₀ hf hgauss
  refine energy_tail_bounds hθ hf hi ?_ hF iF hlaw
  rw [energyThreshold, add_sub_cancel_left, mul_div_cancel₀ _ hθ.ne']
  exact add_le_add_right hM _

end FengWangKac
