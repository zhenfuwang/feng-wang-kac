import FengWangKac.Localization

/-!
# Entropy of the high-energy branch

Lemma 3.3 of Feng and Wang, arXiv:2612.05077v1. The dynamical inputs are
conservation of the energy law and contraction of finite relative entropy
against the Maxwellian for the high-energy solution. The initial Gaussian
upper bound and a later Gaussian lower bound control the changes of reference.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {f₀ f : Velocity → ℝ} {F : Configuration N → ℝ}
variable {L c C q : ℝ} {ξ : ℝ → ℝ}

/-- Normalizing factor in dimension three. -/
def maxwellianScale : ℝ := (2 * π) ^ (3 / 2 : ℝ)

theorem maxwellianScale_pos : 0 < maxwellianScale := by
  unfold maxwellianScale
  positivity

/-- The standard centered Maxwellian with unit temperature. -/
def maxwellian (v : Velocity) : ℝ :=
  maxwellianScale⁻¹ * exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)

theorem maxwellian_pos (v : Velocity) : 0 < maxwellian v :=
  mul_pos (inv_pos.mpr maxwellianScale_pos) (exp_pos _)

theorem integral_maxwellian : (∫ v, maxwellian v) = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Velocity)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hs : (π / (1 / 2)) ^ (Module.finrank ℝ Velocity / 2 : ℝ) = maxwellianScale := by
    rw [show π / (1 / 2) = 2 * π by ring]
    simp [Velocity, maxwellianScale]
  unfold maxwellian
  rw [integral_const_mul, h, hs, inv_mul_cancel₀ maxwellianScale_pos.ne']

theorem log_maxwellian (v : Velocity) :
    log (maxwellian v) = -log maxwellianScale - ‖v‖ ^ 2 / 2 := by
  rw [maxwellian, log_mul (inv_pos.mpr maxwellianScale_pos).ne' (exp_pos _).ne',
    log_inv, log_exp]
  ring

/-- A one-particle log-ratio bound adds over the tensor product. -/
theorem tensorDensity_log_difference_le {g : Velocity → ℝ} {B : ℝ}
    (hf : ∀ v, 0 < f v) (hg : ∀ v, 0 < g v)
    (hb : ∀ᵐ v ∂volume, log (f v) - log (g v) ≤ B * bracket v ^ 2) :
    ∀ᵐ V : Configuration N ∂volume,
      log (tensorDensity f V) - log (tensorDensity g V) ≤ B * energy V := by
  have hi : ∀ᵐ V : Configuration N ∂volume, ∀ i,
      log (f (V i)) - log (g (V i)) ≤ B * bracket (V i) ^ 2 :=
    Filter.eventually_all.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => (volume : Measure Velocity))
        (i := i)).eventually hb
  filter_upwards [hi] with V hV
  rw [tensorDensity, tensorDensity, log_prod _ _ (fun i _ => (hf (V i)).ne'),
    log_prod _ _ (fun i _ => (hg (V i)).ne'), ← Finset.sum_sub_distrib, energy, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hV i

private theorem initial_maxwellian_log_bound (hL : 0 < L) (hf₀ : ∀ v, 0 < f₀ v)
    (hgauss : ∀ᵐ v ∂volume, f₀ v ≤ L * exp (-‖v‖ ^ 2 / L)) :
    ∀ᵐ V : Configuration N ∂volume,
      log (tensorDensity f₀ V) - log (tensorDensity maxwellian V) ≤
      (L + |log maxwellianScale| + 1) * energy V := by
  apply tensorDensity_log_difference_le hf₀ maxwellian_pos
  filter_upwards [hgauss] with v hv
  have hu : log (f₀ v) ≤ L := by
    refine (log_le_self (hf₀ v).le).trans (hv.trans (mul_le_of_le_one_right hL.le ?_))
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hL.le)
  rw [log_maxwellian, bracket_sq]
  linarith only [hu, le_abs_self (log maxwellianScale), sq_nonneg ‖v‖,
    mul_nonneg (add_nonneg hL.le (abs_nonneg (log maxwellianScale))) (sq_nonneg ‖v‖)]

private theorem maxwellian_reference_log_bound (hc : 0 < c) (hC : 0 ≤ C)
    (hf : ∀ v, 0 < f v) (hlower : ∀ᵐ v ∂volume, c * exp (-C * ‖v‖ ^ 2) ≤ f v) :
    ∀ᵐ V : Configuration N ∂volume,
      log (tensorDensity maxwellian V) - log (tensorDensity f V) ≤
      (|log maxwellianScale| + |log c| + C) * energy V := by
  apply tensorDensity_log_difference_le maxwellian_pos hf
  filter_upwards [hlower] with v hv
  have h := log_le_log (mul_pos hc (exp_pos _)) hv
  rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at h
  rw [log_maxwellian, bracket_sq]
  linarith only [h, hC, neg_le_abs (log maxwellianScale), neg_le_abs (log c), sq_nonneg ‖v‖,
    mul_nonneg (add_nonneg (abs_nonneg (log maxwellianScale)) (abs_nonneg (log c)))
      (sq_nonneg ‖v‖)]

/-- A supporting line at the mass tail gives the same exponential rate
after accounting for the normalizing factor of the high-energy branch. -/
theorem highEnergy_normalization_cost (hN : 0 < N) (hq : 0 < q)
    (hsmall : q ≤ exp (-2 * (N : ℝ))) :
    -log q * q ≤ 2 * N * exp (-2 * (N : ℝ)) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos (exp_pos (-2 * (N : ℝ))) hq)) hq.le
  rw [log_div (exp_pos _).ne' hq.ne', log_exp, sub_mul (_ / q), div_mul_cancel₀ _ hq.ne'] at h
  linarith only [h, mul_le_mul_of_nonneg_left hsmall (by linarith : 0 ≤ 2 * (N : ℝ) - 1)]

/-- The high-energy branch has a finite energy moment. Its mass times that
moment is bounded by the tail energy of the unlocalized solution. -/
theorem highEnergy_moment (hN : 0 < N) (hL : 0 < L) (hq : 0 < q)
    (hf₀ : ∀ v, 0 < f₀ v) (i₀ : Integrable f₀)
    (hgauss : ∀ᵐ v ∂volume, f₀ v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (iF : Integrable F)
    (hlaw : PreservesEnergyLaw (tensorDensity f₀) F)
    (hξ : ∀ x, 0 ≤ x → ξ x ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ x, 0 ≤ x → x ≤ energyThreshold L - 1 → ξ x = 1)
    (iD : Integrable (localizedDensity (1 - energyCutoff ξ) F q)) :
    Integrable (fun V => energy V * localizedDensity (1 - energyCutoff ξ) F q V) ∧
    q * (∫ V, energy V * localizedDensity (1 - energyCutoff ξ) F q V) ≤
      exp (-2 * (N : ℝ)) / energyTilt L := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hθ : 0 < 2 * energyTilt L := by unfold energyTilt; positivity
  have h₀ : ∀ᵐ v ∂volume, 0 ≤ f₀ v := ae_of_all _ fun v => (hf₀ v).le
  obtain ⟨hi, _⟩ := hlaw.exponential_moment (tiltedDensity_of_gaussian hL i₀ h₀ hgauss).1
  have iE : Integrable (fun V => energy V * F V) := by
    refine (hi.div_const (2 * energyTilt L)).mono'
      (continuous_energy.aestronglyMeasurable.mul iF.aestronglyMeasurable) ?_
    filter_upwards [hF] with V hV
    have he : 0 ≤ energy V := hn.le.trans (energy_ge_count V)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg he hV), le_div_iff₀' hθ, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hV
    linarith only [add_one_le_exp (2 * energyTilt L * energy V)]
  let T := energyTail (energyThreshold L) N
  let U := T.indicator (fun V => energy V * F V)
  let D := localizedDensity (1 - energyCutoff ξ) F q
  have iU : Integrable U := iE.indicator measurableSet_energyTail
  have he : ∀ᵐ V ∂volume, 0 ≤ energy V * D V ∧ energy V * D V ≤ U V / q := by
    filter_upwards [hF] with V hV
    have hE : 0 ≤ energy V := hn.le.trans (energy_ge_count V)
    have h := div_nonneg hE hn.le
    have hx := hξ _ h
    change 0 ≤ energy V * ((1 - ξ (energy V / N)) * F V / q) ∧
      energy V * ((1 - ξ (energy V / N)) * F V / q) ≤ U V / q
    refine ⟨mul_nonneg hE (div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hV) hq.le), ?_⟩
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hq.le
    unfold U
    by_cases hT : V ∈ T
    · rw [Set.indicator_of_mem hT]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hV (sub_le_self _ hx.1)) hE
    · have hle : energy V ≤ (energyThreshold L - 1) * N := le_of_not_gt hT
      rw [Set.indicator_of_notMem hT, hone _ h ((div_le_iff₀ hn).mpr hle),
        sub_self, zero_mul, mul_zero]
  have iED : Integrable (fun V => energy V * D V) := by
    refine (iU.div_const q).mono'
      (continuous_energy.aestronglyMeasurable.mul iD.aestronglyMeasurable) ?_
    filter_upwards [he] with V hv
    rw [Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2
  refine ⟨iED, ?_⟩
  have h := integral_mono_ae iED (iU.div_const q) (he.mono fun _ hv => hv.2)
  rw [integral_div, le_div_iff₀' hq] at h
  unfold U T at h
  rw [integral_indicator measurableSet_energyTail] at h
  exact h.trans (energy_tail_of_gaussian hL i₀ h₀ hgauss hF iF hlaw).2

private theorem entropy_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hy.le
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne', sub_mul (y / x), div_mul_cancel₀ _ hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  linarith

/-- Change reference under an upper bound on its log ratio. The proof
establishes finiteness of the new entropy using the Gibbs lower bound. -/
theorem normalizedEntropy_change_reference {D X Y U : Configuration N → ℝ} {B : ℝ}
    (hD : ∀ᵐ V ∂volume, 0 ≤ D V) (iD : Integrable D)
    (hX : ∀ V, 0 < X V) (hY : ∀ V, 0 < Y V) (iY : Integrable Y)
    (iED : Integrable (fun V => energy V * D V))
    (iU : Integrable U) (hU : entropyDensity D X ≤ᵐ[volume] U)
    (hlog : ∀ᵐ V ∂volume, log (X V) - log (Y V) ≤ B * energy V) :
    Integrable (entropyDensity D Y) ∧
      normalizedEntropy D Y ≤ (N : ℝ)⁻¹ * ((∫ V, U V) + B * ∫ V, energy V * D V) := by
  have hlow : (D - Y) ≤ᵐ[volume] entropyDensity D Y := by
    filter_upwards [hD] with V hv
    exact entropy_lower hv (hY V)
  have hu : entropyDensity D Y ≤ᵐ[volume] fun V => U V + B * (energy V * D V) := by
    filter_upwards [hD, hU, hlog] with V hd hv hb
    change D V * log (D V / X V) ≤ U V at hv
    change D V * log (D V / Y V) ≤ U V + B * (energy V * D V)
    rcases hd.eq_or_lt with hz | hp
    · simpa only [← hz, zero_mul, mul_zero, add_zero] using hv
    rw [log_div hp.ne' (hX V).ne'] at hv
    rw [log_div hp.ne' (hY V).ne']
    linarith only [hv, mul_le_mul_of_nonneg_right hb hp.le]
  have hm : AEStronglyMeasurable (entropyDensity D Y) volume :=
    (iD.aemeasurable.mul (iD.aemeasurable.div iY.aemeasurable).log).aestronglyMeasurable
  have iH := integrable_of_le_of_le hm hlow hu (iD.sub iY) (iU.add (iED.const_mul B))
  have h := integral_mono_ae iH (iU.add (iED.const_mul B)) hu
  rw [integral_add' iU (iED.const_mul B), integral_const_mul] at h
  exact ⟨iH, mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg _))⟩

/-- Contraction against the stationary Maxwellian propagates finiteness of entropy.
The densities in this hypothesis are the normalized high-energy solutions. -/
def MaxwellianEntropyContraction (D₀ D : Configuration N → ℝ) : Prop :=
  Integrable (entropyDensity D₀ (tensorDensity maxwellian)) →
    Integrable (entropyDensity D (tensorDensity maxwellian)) ∧
    normalizedEntropy D (tensorDensity maxwellian) ≤
      normalizedEntropy D₀ (tensorDensity maxwellian)

/-- Coefficient in the exponential bound. The dependence on the later density
is only through its Gaussian lower bound with constants `c` and `C`. -/
def highEnergyConstant (L c C : ℝ) : ℝ :=
  2 + ((L + |log maxwellianScale| + 1) + (|log maxwellianScale| + |log c| + C)) / energyTilt L

theorem two_le_highEnergyConstant (hL : 0 < L) (c : ℝ) (hC : 0 ≤ C) :
    2 ≤ highEnergyConstant L c C := by
  unfold highEnergyConstant energyTilt
  exact le_add_of_nonneg_right (by positivity)

private theorem highEnergy_combine {n θ e b b' m₀ m a₀ a z : ℝ}
    (hn : 1 ≤ n) (hθ : 0 < θ) (he : 0 ≤ e)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hq : 0 < q) (hsmall : -log q * q ≤ 2 * n * e)
    (hm₀ : q * m₀ ≤ e / θ) (hm : q * m ≤ e / θ)
    (hinit : a₀ ≤ n⁻¹ * (-log q + b * m₀)) (hcontract : a ≤ a₀)
    (hfinal : z ≤ a + n⁻¹ * (b' * m)) :
    q * z ≤ (2 + (b + b') / θ) * e := by
  have hpos := zero_lt_one.trans_le hn
  rw [← div_eq_inv_mul, le_div_iff₀' hpos] at hinit
  have hz : n * z ≤ n * a + b' * m := by
    have h := mul_le_mul_of_nonneg_left hfinal hpos.le
    rwa [mul_add, mul_inv_cancel_left₀ hpos.ne'] at h
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ ≤ 2 * n * e + (b + b') * (e / θ) := by
      linarith only [hsmall, mul_le_mul_of_nonneg_left hm₀ hb,
        mul_le_mul_of_nonneg_left hm hb', mul_le_mul_of_nonneg_left hz hq.le,
        mul_le_mul_of_nonneg_left hinit hq.le,
        mul_le_mul_of_nonneg_left hcontract (mul_nonneg hpos.le hq.le)]
    _ ≤ 2 * n * e + n * ((b + b') * (e / θ)) :=
      add_le_add_left (le_mul_of_one_le_left (by positivity) hn) _
    _ = _ := by ring

/-- The high-energy estimate of Lemma 3.3, with rate `exp (-2 N)`.
Here `F` is the particle density and `f` is the one-particle reference at
the observation time. No integrability assumption on a branch entropy is
needed. The zero-mass case contributes zero. -/
theorem high_bound (hN : 0 < N) (hL : 0 < L) (hc : 0 < c) (hC : 0 ≤ C)
    (hf₀ : ∀ v, 0 < f₀ v) (hm₀ : (∫ v, f₀ v) = 1)
    (hgauss : ∀ᵐ v ∂volume, f₀ v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hf : ∀ v, 0 < f v) (hm : (∫ v, f v) = 1)
    (hlower : ∀ᵐ v ∂volume, c * exp (-C * ‖v‖ ^ 2) ≤ f v)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hlaw : PreservesEnergyLaw (tensorDensity f₀) F)
    (hcut : Measurable ξ) (hξ : ∀ x, 0 ≤ x → ξ x ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ x, 0 ≤ x → x ≤ energyThreshold L - 1 → ξ x = 1)
    (hqeq : q = 1 - cutoffMass (N := N) ξ (tensorDensity f₀))
    (hcontract : MaxwellianEntropyContraction
      (localizedDensity (1 - energyCutoff ξ) (tensorDensity f₀) q)
      (localizedDensity (1 - energyCutoff ξ) F q)) :
    q * normalizedEntropy (localizedDensity (1 - energyCutoff ξ) F q) (tensorDensity f) ≤
      highEnergyConstant L c C * exp (-2 * (N : ℝ)) := by
  let F₀ := tensorDensity (N := N) f₀
  let χ : Configuration N → ℝ := 1 - energyCutoff ξ
  have hχ (V : Configuration N) : χ V ∈ Set.Icc (0 : ℝ) 1 := by
    have hx := hξ _ (div_nonneg ((Nat.cast_nonneg N).trans (energy_ge_count V))
      (Nat.cast_nonneg N))
    exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have i₀ := Integrable.of_integral_ne_zero (hm₀.trans_ne one_ne_zero)
  have iF₀ : Integrable F₀ := tensorDensity_integrable i₀
  have hF₀ : ∀ᵐ V ∂volume, 0 ≤ F₀ V := ae_of_all _ fun V => (tensorDensity_pos hf₀ V).le
  have mχ₀ : (∫ V, χ V * F₀ V) = q :=
    (energyCutoff_mass hN hF₀ iF₀ (tensorDensity_mass_one hm₀) hcut hξ hone).1.trans hqeq.symm
  have hqn : 0 ≤ q := (integral_nonneg (fun V =>
    mul_nonneg (hχ V).1 (tensorDensity_pos hf₀ V).le)).trans_eq mχ₀
  rcases hqn.eq_or_lt with hz | hq
  · rw [← hz, zero_mul]
    exact mul_nonneg (le_trans zero_le_two (two_le_highEnergyConstant hL c hC)) (exp_pos _).le
  let D₀ := localizedDensity χ F₀ q
  let D := localizedDensity χ F q
  have mD₀ : (∫ V, D₀ V) = 1 := integral_localizedDensity hq mχ₀
  have iD₀ : Integrable D₀ := Integrable.of_integral_ne_zero (mD₀.trans_ne one_ne_zero)
  have hD₀ : ∀ᵐ V ∂volume, 0 ≤ D₀ V := ae_of_all _ fun V =>
    div_nonneg (mul_nonneg (hχ V).1 (tensorDensity_pos hf₀ V).le) hq.le
  have mχ : (∫ V, χ V * F V) = q := (hlaw.complementary_mass_eq iF₀ hcut hξ).trans mχ₀
  have iD : Integrable D :=
    Integrable.of_integral_ne_zero ((integral_localizedDensity hq mχ).trans_ne one_ne_zero)
  have hD : ∀ᵐ V ∂volume, 0 ≤ D V := by
    filter_upwards [hF] with V hv
    exact div_nonneg (mul_nonneg (hχ V).1 hv) hq.le
  have iF : Integrable F := by
    have hi := hlaw (fun _ => 1) measurable_const (by simpa only [one_mul] using iF₀)
    simpa only [one_mul] using hi.1
  obtain ⟨iE₀, hE₀⟩ := highEnergy_moment hN hL hq hf₀ i₀ hgauss hF₀ iF₀
    (PreservesEnergyLaw.refl _) hξ hone iD₀
  obtain ⟨iE, hE⟩ := highEnergy_moment hN hL hq hf₀ i₀ hgauss hF iF hlaw hξ hone iD
  -- Initially the cutoff can increase the log ratio by at most -log q.
  have hu : entropyDensity D₀ F₀ ≤ᵐ[volume] fun V => D₀ V * (-log q) := by
    filter_upwards [hD₀] with V hv
    change D₀ V * log (D₀ V / F₀ V) ≤ D₀ V * (-log q)
    rcases hv.eq_or_lt with hz | hp
    · simp [← hz]
    have hpos : 0 < F₀ V := tensorDensity_pos hf₀ V
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [← log_inv]
    apply log_le_log (div_pos hp hpos)
    rw [div_le_iff₀ hpos]
    change χ V * F₀ V / q ≤ q⁻¹ * F₀ V
    rw [div_eq_mul_inv, mul_comm q⁻¹]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hpos.le (hχ V).2) (inv_pos.mpr hq).le
  have iM := Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)
  obtain ⟨iH₀, hinit⟩ := normalizedEntropy_change_reference hD₀ iD₀
    (tensorDensity_pos hf₀) (tensorDensity_pos maxwellian_pos) (tensorDensity_integrable iM)
    iE₀ (iD₀.mul_const (-log q)) hu (initial_maxwellian_log_bound hL hf₀ hgauss)
  rw [integral_mul_const, mD₀, one_mul] at hinit
  -- Entropy contracts relative to equilibrium. Change reference to the Landau solution.
  obtain ⟨iH, hmon⟩ := hcontract iH₀
  have iref := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  obtain ⟨_, hfinal⟩ := normalizedEntropy_change_reference hD iD
    (tensorDensity_pos maxwellian_pos) (tensorDensity_pos hf) (tensorDensity_integrable iref)
    iE iH (ae_of_all _ fun _ => le_rfl) (maxwellian_reference_log_bound hc hC hf hlower)
  rw [mul_add] at hfinal
  have htail : q ≤ exp (-2 * (N : ℝ)) := hqeq.trans_le
    (cutoffMass_tail_of_gaussian hN hL (fun v => (hf₀ v).le) hm₀ hgauss hcut hξ hone)
  exact highEnergy_combine (by exact_mod_cast hN) (by unfold energyTilt; positivity)
    (exp_pos _).le (by positivity) (by positivity) hq
    (highEnergy_normalization_cost hN hq htail) hE₀ hE hinit hmon hfinal

end FengWangKac
