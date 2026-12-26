import FengWangKac.ShortTailMoment
import FengWangKac.HighEnergy

/-!
# High-energy entropy from a polynomial lower bound on the logarithm

The lower estimate needed at late times is weaker than a Gaussian.
A fifth power of the velocity bracket in the exponent suffices.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortTail

variable {N : ℕ} {G : Configuration N → ℝ} {L q C : ℝ} {f : Velocity → ℝ}

private theorem logarithm (hL : 0 < L) (hC : 0 ≤ C)
    (hf : ∀ v, exp (-C * bracket v ^ 5) ≤ f v) (V : Configuration N) :
    log (tensorDensity (upper L) V) - log (tensorDensity f V) ≤
      N * (L+C) * ((5:ℝ) / energyTilt L) ^ 5 * exp (energyTilt L * energy V) := by
  have hp (v) := (exp_pos _).trans_le (hf v)
  have hb (i : Fin N) : log (upper L (V i)) - log (f (V i)) ≤
      (L+C) * (((5:ℝ) / energyTilt L) ^ 5 * exp (energyTilt L * energy V)) := by
    have hx := log_le_log (exp_pos _) (hf (V i))
    rw [log_exp] at hx
    have hu := (log_le_self (upper_pos hL (V i)).le).trans
      (mul_le_of_le_one_right hL.le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (inv_nonneg.mpr hL.le)) (sq_nonneg _))))
    have h₁ : L ≤ L * bracket (V i)^5 :=
      le_mul_of_one_le_right hL.le (one_le_pow₀ (bracket_ge_one _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_ofNat] using bracket_le_exp hL (by decide : 0 < (5:ℕ)) V i)
      (add_nonneg hL.le hC))
    linarith only [h₁,hx,hu]
  rw [tensorDensity,tensorDensity,log_prod _ _ (fun i _ => (upper_pos hL (V i)).ne'),
    log_prod _ _ (fun i _ => (hp (V i)).ne'),← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def lateConstant (L C : ℝ) : ℝ := 2 + (L+C) * ((5:ℝ) / energyTilt L) ^ 5

theorem lateConstant_pos (hL : 0 < L) (hC : 0 ≤ C) : 0 < lateConstant L C := by
  have := tilt_pos hL
  unfold lateConstant
  positivity

theorem Dominated.entropy (h : Dominated L G) (hN : 0 < N)
    (hL : 0 < L) (hC : 0 ≤ C) (hq : 0 < q) (hm : (∫ V, G V) = q)
    (hu : ∀ᵐ V ∂volume, G V ≤ tensorDensity (upper L) V)
    (hf : ∀ v, exp (-C * bracket v ^ 5) ≤ f v)
    (he : Integrable (entropyDensity (fun V => G V / q) (tensorDensity f))) :
    q * normalizedEntropy (fun V => G V / q) (tensorDensity f) ≤
      lateConstant L C * exp (-2 * (N:ℝ)) := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne hq.ne')
  have hq' : q ≤ exp (-2 * (N:ℝ)) := by
    have hle := integral_mono_ae hi ((tensorDensity_integrable
      (reference_integrable hL)).const_mul _) (h.plain hL)
    rwa [hm,integral_const_mul,tensorDensity_mass_one (reference_mass hL),mul_one] at hle
  have hn : 0 < (N:ℝ) := by positivity
  obtain ⟨hw,hb⟩ := h.weighted hL hi
  have hp (v) := (exp_pos _).trans_le (hf v)
  let A := (N:ℝ) * (L+C) * ((5:ℝ) / energyTilt L) ^ 5
  have hA : 0 ≤ A := by have := tilt_pos hL; unfold A; positivity
  have hh : (∫ V, q * entropyDensity (fun W => G W / q) (tensorDensity f) V) ≤
      ∫ V, A * (exp (energyTilt L * energy V) * G V) + -log q * G V := by
    refine integral_mono_ae (he.const_mul q) ((hw.const_mul A).add (hi.const_mul _)) ?_
    filter_upwards [h,hu] with V hv hv'
    simp only [entropyDensity]
    rcases hv.1.eq_or_lt with hz | hz
    · simp [← hz]
    rw [log_div (div_pos hz hq).ne' (tensorDensity_pos hp V).ne',
      log_div hz.ne' hq.ne',← mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
    have hl : log (G V) - log (tensorDensity f V) ≤ A * exp (energyTilt L * energy V) :=
      (sub_le_sub (log_le_log hz hv') le_rfl).trans (logarithm hL hC hf V)
    linarith only [mul_le_mul_of_nonneg_right hl hz.le]
  rw [integral_const_mul,integral_add (hw.const_mul A) (hi.const_mul _),
    integral_const_mul,integral_const_mul,hm] at hh
  rw [normalizedEntropy,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ hn]
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hb hA)
    (highEnergy_normalization_cost hN hq hq')).trans_eq ?_)
  unfold A lateConstant
  ring

end FengWangKac.ShortTail
