import FengWangKac.SharpTailMoment

/-!
# The exponential tail at a common energy threshold

The choice of K uses only the two exponents of the envelope and covers
every positive particle count, every larger threshold and every power
between one and the maximum power.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L p K : ℝ}

def powerThreshold (l L : ℝ) := ((∫ v, tailMajorant l L v) + 2) / (l / 8)

theorem powerThreshold_pos (hl : 0 < l) (L : ℝ) : 0 < powerThreshold l L := by
  have hm : 0 ≤ ∫ v, tailMajorant l L v :=
    integral_nonneg fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le
  unfold powerThreshold
  positivity

theorem PowerEnvelope.weighted_tail (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hp : 1 ≤ p) (hq : p ≤ powerMax l L)
    (hK : powerThreshold l L ≤ K) :
    (∫ V in (lowEnergy K N)ᶜ, (1 + energy V)^2 * powerDensity P G p V) ≤ exp (-2 * (N:ℝ)) := by
  let U := fun V => (1 + energy V)^2 * powerDensity P G p V
  let θ := l / 8
  let M := ∫ v, tailMajorant l L v
  let b := exp (-(θ * (K * N)))
  have hθ : 0 < θ := by unfold θ; positivity
  have hb : 0 < b := exp_pos _
  have hm : 0 ≤ M := integral_nonneg fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le
  have hmk : M + 2 ≤ θ * K := (div_le_iff₀' hθ).mp hK
  have hi : Integrable U := hP.weighted_integrable hG hl hL hn hp hq
  have hT := tensorDensity_integrable (N := N) (tailMajorant_integrable hl L)
  have ht : 0 ≤ᵐ[volume] tensorDensity (N := N) (tailMajorant l L) :=
    ae_of_all _ (tensorDensity_nonneg fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
  calc
    _ ≤ ∫ V in (lowEnergy K N)ᶜ, b * tensorDensity (tailMajorant l L) V := by
      refine integral_mono_ae hi.integrableOn (hT.const_mul b).integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_lowEnergy.compl,
        ae_restrict_of_ae (hP.weighted_upper hG hl hL hn hp hq),
        ae_restrict_of_ae (hP.power_pos hG p)] with V hv h₁ h₂
      have he : K * N < energy V := lt_of_not_ge hv
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hb.le)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by
        unfold b θ
        rw [← exp_add,one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left he.le (show 0 ≤ l / 8 by positivity)])
    _ ≤ ∫ V : Configuration N, b * tensorDensity (tailMajorant l L) V :=
      setIntegral_le_integral (hT.const_mul b) (ht.mono fun _ hv => mul_nonneg hb.le hv)
    _ ≤ _ := by
      rw [integral_const_mul,integral_tensorDensity]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm
        (show M ≤ exp M by linarith only [add_one_le_exp M]) N) hb.le).trans ?_
      unfold b
      rw [← exp_nat_mul,← exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hmk (Nat.cast_nonneg (α := ℝ) N)]

theorem PowerEnvelope.mass_lower (hP : PowerEnvelope l L P)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hK : powerThreshold l L ≤ K) :
    1 / 2 ≤ ∫ V in lowEnergy K N, P V := by
  have hq := (powerMax_gt_one hl hL).le
  have h := hP.weighted_tail hP hl hL hn le_rfl hq hK
  have ha : (∫ V in (lowEnergy K N)ᶜ, P V) ≤ exp (-2 * (N:ℝ)) := by
    refine le_trans ?_ h
    refine integral_mono_ae hP.integrable.integrableOn
      (hP.weighted_integrable hP hl hL hn le_rfl hq).integrableOn ?_
    filter_upwards [ae_restrict_of_ae hP.nonneg,ae_restrict_of_ae (hP.power_one P)]
      with V hv he
    have hv' : 0 ≤ energy V := (Nat.cast_nonneg _).trans (energy_ge_count V)
    rw [he]
    exact le_mul_of_one_le_left hv (by nlinarith only [hv',sq_nonneg (energy V)])
  have hb : exp (-2 * (N:ℝ)) ≤ 1 / 2 := by
    rw [neg_mul,exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
    linarith only [hn',add_one_le_exp (2 * N)]
  rw [setIntegral_compl measurableSet_lowEnergy hP.integrable,hP.mass] at ha
  linarith only [ha,hb]

end FengWangKac.Sharp
