import FengWangKac.Entropy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp

/-!
# Entropy cost of rare events

Proposition 5.5 of Feng and Wang, arXiv:2612.05077v1. For a measurable set
`B` let `q` be its probability under `F` and `p` its reference probability
under `G`. Integrating a supporting line of the relative entropy integrand
on each part of the partition gives the binary divergence, including the
endpoints `q = 0` and `q = 1`. The entropy in the paper's binary bound is
the total entropy, equal to `N * normalizedEntropy F G` for positive `N`.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ}

/-- Probability densities for which the real-valued entropy integral is finite. -/
structure EntropyPair (F G : Configuration N → ℝ) : Prop where
  nonneg : ∀ᵐ V ∂volume, 0 ≤ F V
  pos : ∀ᵐ V ∂volume, 0 < G V
  mass : ∫ V, F V = 1
  reference_mass : ∫ V, G V = 1
  integrable : Integrable (entropyDensity F G)

/-- Relative entropy of the two induced Bernoulli laws. -/
def binaryDivergence (q p : ℝ) : ℝ :=
  q * log (q / p) + (1 - q) * log ((1 - q) / (1 - p))

private theorem entropy_supporting_line {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hr : 0 < r) :
    x * log r + x - r * y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (mul_pos hr hy).le
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos (mul_pos hr hy) hx)) hx.le
  rw [log_div (mul_pos hr hy).ne' hx.ne', log_mul hr.ne' hy.ne', sub_mul (r * y / x),
    div_mul_cancel₀ _ hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  linarith

private theorem mul_log_ratio {x y : ℝ} (hy : 0 < y) :
    x * log (x / y) = x * log x - x * log y := by
  by_cases hx : x = 0
  · simp [hx]
  rw [log_div hx hy.ne', mul_sub]

/-- The cost of replacing the binary entropy by its maximum is at most log 2. -/
theorem binaryDivergence_lower_bound {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q * log (1 / p) - log 2 ≤ binaryDivergence q p := by
  have hs (x : ℝ) (hx : 0 ≤ x) := entropy_supporting_line hx zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [one_div, log_inv, mul_one, div_one] at hs
  have hq₁ := sub_nonneg.mpr hq'
  have hp₁ := sub_pos.mpr hp'
  have hlog := log_nonpos hp₁.le (show 1 - p ≤ 1 by linarith)
  rw [binaryDivergence, mul_log_ratio hp, mul_log_ratio hp₁, one_div, log_inv]
  linarith only [hs q hq, hs (1 - q) hq₁, mul_nonpos_of_nonneg_of_nonpos hq₁ hlog]

namespace EntropyPair

variable {F G : Configuration N → ℝ} {B : Set (Configuration N)} {p q : ℝ}

theorem integrable_left (h : EntropyPair F G) : Integrable F :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

theorem integrable_right (h : EntropyPair F G) : Integrable G :=
  Integrable.of_integral_ne_zero (h.reference_mass.trans_ne one_ne_zero)

theorem entropy_nonneg (h : EntropyPair F G) : 0 ≤ normalizedEntropy F G :=
  normalizedEntropy_nonneg h.nonneg h.pos h.integrable_left h.integrable_right h.integrable
    h.mass h.reference_mass

theorem reference_event_pos (h : EntropyPair F G) (hq : 0 < ∫ V in B, F V) :
    0 < ∫ V in B, G V := by
  have hG : 0 ≤ᵐ[volume] G := h.pos.mono fun _ hx => hx.le
  refine (setIntegral_nonneg_of_ae hG).lt_of_ne ?_
  intro hp
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hG)
    h.integrable_right.integrableOn).mp hp.symm
  have hfzero : F =ᵐ[volume.restrict B] 0 := by
    filter_upwards [ae_restrict_of_ae h.pos, hzero] with V hv hg
    exact (hv.ne' hg).elim
  exact hq.ne' (by simpa using integral_congr_ae hfzero)

/-- One cell of the partition. A zero-mass cell contributes exactly zero. -/
theorem event_entropy (h : EntropyPair F G)
    (hq : ∫ V in B, F V = q) (hp : ∫ V in B, G V = p) :
    q * log (q / p) ≤ ∫ V in B, entropyDensity F G V := by
  have hq₀ : 0 ≤ q := (setIntegral_nonneg_of_ae h.nonneg).trans_eq hq
  rcases hq₀.eq_or_lt with hq₀ | hq₀
  · have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae h.nonneg)
      h.integrable_left.integrableOn).mp (hq.trans hq₀.symm)
    have he : entropyDensity F G =ᵐ[volume.restrict B] 0 := by
      filter_upwards [hzero] with V hv
      simp [entropyDensity, hv]
    rw [← hq₀, integral_congr_ae he]
    simp
  have hp₀ : 0 < p := (h.reference_event_pos (hq.symm ▸ hq₀)).trans_eq hp
  let r := q / p
  have hr : 0 < r := div_pos hq₀ hp₀
  have hline : (fun V => F V * log r + F V - r * G V) ≤ᵐ[volume.restrict B]
      entropyDensity F G := by
    filter_upwards [ae_restrict_of_ae h.nonneg, ae_restrict_of_ae h.pos] with V hx hy
    exact entropy_supporting_line hx hy hr
  have iF : Integrable F (volume.restrict B) := h.integrable_left.integrableOn
  have iG : Integrable G (volume.restrict B) := h.integrable_right.integrableOn
  have hi := integral_mono_ae (((iF.mul_const (log r)).add iF).sub (iG.const_mul r))
    h.integrable.integrableOn hline
  rw [integral_sub' ((iF.mul_const (log r)).add iF) (iG.const_mul r),
    integral_add' (iF.mul_const (log r)) iF, integral_mul_const, integral_const_mul, hq, hp] at hi
  unfold r at hi
  rwa [div_mul_cancel₀ _ hp₀.ne', add_sub_cancel_right] at hi

/-- The first inequality of Proposition 5.5 for the event and its complement. -/
theorem binary_entropy (h : EntropyPair F G) (hN : 0 < N) (hB : MeasurableSet B)
    (hq : ∫ V in B, F V = q) (hp : ∫ V in B, G V = p) :
    binaryDivergence q p ≤ N * normalizedEntropy F G := by
  have hqc : ∫ V in Bᶜ, F V = 1 - q := by
    rw [setIntegral_compl hB h.integrable_left, h.mass, hq]
  have hpc : ∫ V in Bᶜ, G V = 1 - p := by
    rw [setIntegral_compl hB h.integrable_right, h.reference_mass, hp]
  rw [normalizedEntropy, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne'),
    ← integral_add_compl hB h.integrable]
  exact add_le_add (h.event_entropy hq hp) (h.event_entropy hqc hpc)

/-- The usual rare-event estimate, also valid for reference mass zero or one. -/
theorem event_cost (h : EntropyPair F G) (hN : 0 < N) (hB : MeasurableSet B)
    (hq : ∫ V in B, F V = q) (hp : ∫ V in B, G V = p) :
    q * log (1 / p) - log 2 ≤ N * normalizedEntropy F G := by
  have hq₀ : 0 ≤ q := (setIntegral_nonneg_of_ae h.nonneg).trans_eq hq
  have hq₁ : q ≤ 1 :=
    hq.symm.trans_le ((setIntegral_le_integral h.integrable_left h.nonneg).trans_eq h.mass)
  have hH := mul_nonneg (Nat.cast_nonneg N) h.entropy_nonneg
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  rcases hq₀.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
    exact (sub_nonpos.mpr hl).trans hH
  have hp₀ : 0 < p := (h.reference_event_pos (hq.symm ▸ hpos)).trans_eq hp
  rcases lt_or_ge p 1 with hlt | hge
  · exact (binaryDivergence_lower_bound hp₀ hlt hpos.le hq₁).trans (h.binary_entropy hN hB hq hp)
  · rw [one_div, log_inv]
    exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hq₀
      (neg_nonpos.mpr (log_nonneg hge))).trans hl)).trans hH

/-- A density supported in the event gives that event full probability. -/
theorem event_mass_one (h : EntropyPair F G) (hB : MeasurableSet B)
    (hsupp : F =ᵐ[volume.restrict Bᶜ] 0) : ∫ V in B, F V = 1 := by
  have hm := integral_add_compl hB h.integrable_left
  rw [integral_congr_ae hsupp, h.mass] at hm
  simpa using hm

/-- If `F` vanishes almost everywhere outside `B`, the loss of log 2 disappears. -/
theorem support_cost (h : EntropyPair F G) (hN : 0 < N) (hB : MeasurableSet B)
    (hsupp : F =ᵐ[volume.restrict Bᶜ] 0) :
    log (1 / (∫ V in B, G V)) ≤ N * normalizedEntropy F G := by
  simpa [binaryDivergence] using h.binary_entropy hN hB (h.event_mass_one hB hsupp) rfl

private theorem log_mass_bound {p C c : ℝ} (hp : 0 < p) (hC : 0 < C)
    (hsmall : p ≤ C * exp (-c * N)) :
    c * N - log C ≤ log (1 / p) := by
  have h := log_le_log hp hsmall
  rw [log_mul hC.ne' (exp_pos _).ne', log_exp] at h
  rw [one_div, log_inv]
  linarith

/-- A density supported in an exponentially rare event pays a linear entropy cost. -/
theorem exponential_support_cost (h : EntropyPair F G) (hN : 0 < N) (hB : MeasurableSet B)
    (hsupp : F =ᵐ[volume.restrict Bᶜ] 0) {C c : ℝ} (hC : 0 < C)
    (hsmall : (∫ V in B, G V) ≤ C * exp (-c * N)) :
    c * N - log C ≤ N * normalizedEntropy F G := by
  have hp := h.reference_event_pos (zero_lt_one.trans_eq (h.event_mass_one hB hsupp).symm)
  exact (log_mass_bound hp hC hsmall).trans (h.support_cost hN hB hsupp)

/-- An explicit constant for the last estimate of Proposition 5.5. -/
def rareEventConstant (C c : ℝ) : ℝ := (1 + |log C| + log 2) / c

theorem rareEventConstant_pos {C c : ℝ} (hc : 0 < c) : 0 < rareEventConstant C c :=
  div_pos (add_pos_of_pos_of_nonneg (by positivity) (log_nonneg (by norm_num))) hc

/-- The normalized entropy controls the probability of an exponentially rare event.
The reference density in Proposition 5.5 is the tensor law. No support restriction
on the first density is needed for this probability bound. -/
theorem rare_event_mass_le (h : EntropyPair F G) (hN : 0 < N) (hB : MeasurableSet B)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hsmall : (∫ V in B, G V) ≤ C * exp (-c * N)) :
    (∫ V in B, F V) ≤ rareEventConstant C c * (normalizedEntropy F G + 1 / N) := by
  let q := ∫ V in B, F V
  have hq : 0 ≤ q := setIntegral_nonneg_of_ae h.nonneg
  have hq₁ : q ≤ 1 :=
    (setIntegral_le_integral h.integrable_left h.nonneg).trans_eq h.mass
  have hH := h.entropy_nonneg
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rcases hq.eq_or_lt with hzero | hpos
  · exact hzero.symm.trans_le (mul_nonneg (rareEventConstant_pos hc).le (by positivity))
  have hl := mul_le_mul_of_nonneg_left (log_mass_bound (h.reference_event_pos hpos) hC hsmall) hq
  have he := h.event_cost hN hB (rfl : (∫ V in B, F V) = q) rfl
  have hlog : q * log C ≤ |log C| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hq).trans
      (mul_le_of_le_one_left (abs_nonneg _) hq₁)
  apply (mul_le_mul_iff_left₀ (mul_pos hc hn)).mp
  calc
    q * (c * N) ≤ N * normalizedEntropy F G + |log C| + log 2 := by
      linarith only [hl, he, hlog]
    _ ≤ (1 + |log C| + log 2) * (N * normalizedEntropy F G + 1) := by
      have ha := add_nonneg (abs_nonneg (log C)) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      linarith only [mul_nonneg ha (mul_nonneg hn.le hH)]
    _ = rareEventConstant C c * (normalizedEntropy F G + 1 / N) * (c * N) := by
      unfold rareEventConstant
      field_simp

/-- On the exceptional branch the constant error can therefore be absorbed
by the normalized entropy and the finite-particle correction. -/
theorem rare_support_bound (h : EntropyPair F G) (hN : 0 < N) (hB : MeasurableSet B)
    (hsupp : F =ᵐ[volume.restrict Bᶜ] 0) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hsmall : (∫ V in B, G V) ≤ C * exp (-c * N)) :
    1 ≤ rareEventConstant C c * (normalizedEntropy F G + 1 / N) :=
  (h.event_mass_one hB hsupp).symm.trans_le (h.rare_event_mass_le hN hB hC hc hsmall)

end EntropyPair
end FengWangKac
