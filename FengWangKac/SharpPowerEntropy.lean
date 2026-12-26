import FengWangKac.SharpPowerGlobal

/-!
# Entropy per particle from the global power estimate

The logarithm of a power moment bounds the unnormalized entropy times
the exponent gap. The comparison therefore gives a factor 1/N on every
finite time interval, with the constant fixed by the two envelope
parameters, the tilted defect coefficient and the interval length.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {l L C K T p M : ℝ} {P G : Configuration N → ℝ}

theorem PowerEnvelope.entropyPair (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) : EntropyPair P G := by
  refine ⟨hP.nonneg,hG.pos,hP.mass,hG.mass,?_⟩
  have hi := hP.weighted_integrable hG hl hL hn le_rfl (powerMax_gt_one hl hL).le
  have hm := hP.integrable.aestronglyMeasurable.mul
    (hP.integrable.aemeasurable.div hG.integrable.aemeasurable).log.aestronglyMeasurable
  refine (hi.const_mul (2 * L)).mono' hm ?_
  filter_upwards [hP.ratio_bounds hG hl hL,hG.power_one P,hP.pos] with V hv he h₁
  have hn' : 0 ≤ energy V := (Nat.cast_nonneg _).trans (energy_ge_count V)
  rw [entropyDensity,Real.norm_eq_abs,abs_mul,abs_of_pos h₁,he]
  refine (mul_le_mul_of_nonneg_left hv h₁.le).trans ?_
  have hx : energy V ≤ (1 + energy V)^2 := by nlinarith only [hn',sq_nonneg (energy V)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * L))
    h₁.le).trans_eq (by ring)

private theorem power_log_test {V : Configuration N} (hp : 0 < P V) (hg : 0 < G V)
    (p M : ℝ) : (p - 1) * entropyDensity P G V + (1 - M) * P V ≤
      exp (-M) * powerDensity P G p V := by
  have h := mul_le_mul_of_nonneg_right
    (add_one_le_exp ((p - 1) * log (P V / G V) - M)) hp.le
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · unfold entropyDensity
    ring
  rw [powerDensity_eq_exp hp hg,log_div hp.ne' hg.ne', ← exp_add,
    show -M + (p * log (P V) - (p - 1) * log (G V)) =
      ((p - 1) * (log (P V) - log (G V)) - M) + log (P V) by ring,exp_add,exp_log hp]

theorem entropy_of_power (h : EntropyPair P G) (hp : 1 < p)
    (hi : Integrable (powerDensity P G p)) (hm : (∫ V, powerDensity P G p V) ≤ exp M) :
    (∫ V, entropyDensity P G V) ≤ M / (p - 1) := by
  have h₁ := h.integrable.const_mul (p - 1)
  have h₂ := h.integrable_left.const_mul (1 - M)
  have he := integral_mono_ae (h₁.add h₂) (hi.const_mul (exp (-M))) (by
    filter_upwards [h.nonneg,h.pos] with V hv hw
    simp only [Pi.add_apply]
    rcases hv.eq_or_lt with hz|hz
    · have hpos : 0 < p := by linarith
      simp [entropyDensity,powerDensity,← hz,zero_rpow hpos.ne']
    exact power_log_test hz hw p M)
  simp only [Pi.add_apply] at he
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,h.mass,
    integral_const_mul] at he
  have ha := he.trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [← exp_add,neg_add_cancel,exp_zero] at ha
  rw [le_div_iff₀ (sub_pos.mpr hp)]
  linarith only [ha]

def globalEntropyBound (l L C T : ℝ) :=
  powerLogBound C (powerMax l L * log 2) T / (globalPower l L C T - 1)

theorem PowerProfiles.normalized_entropy
    {P G : ℝ → Configuration N → ℝ} {A : ℝ → Configuration N → Configuration N}
    (h : PowerProfiles P G l L T)
    (hl : 0 < l) (hL : 0 < L) (hC : 0 ≤ C) (hT : 0 ≤ T) (hn : 0 < N)
    (hd : PowerComparison P G A C K (powerMax l L) T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    normalizedEntropy (P t) (G t) ≤ globalEntropyBound l L C T / N := by
  obtain ⟨hi,hm⟩ := (h.global_estimate hl hL hC hT hn hd).1 t ht
  have he := (h.envelope _ ht).entropyPair (h.reference _ ht) hl hL hn
  have hb := entropy_of_power he (globalPower_mem hl hL hC hT).1 hi hm
  rw [normalizedEntropy,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end FengWangKac.Sharp
