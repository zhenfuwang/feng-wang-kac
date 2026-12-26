import FengWangKac.SharpTailBasic

/-!
# A Gaussian majorant for the tilted density

Take a single exponent p₀ in (1,2] for all times and particle counts.
The estimate for the power density uses the upper bound for the evolved
particle law and the lower bound for the product reference.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L p : ℝ}

def powerMax (l L : ℝ) := 1 + min 1 (l / (2 * L))

theorem powerMax_gt_one (hl : 0 < l) (hL : 0 < L) : 1 < powerMax l L :=
  lt_add_of_pos_right _ (lt_min zero_lt_one (by positivity))

theorem powerMax_le_two (l L : ℝ) : powerMax l L ≤ 2 := by
  unfold powerMax
  linarith only [min_le_left (1 : ℝ) (l / (2 * L))]

theorem powerMax_decay (hl : 0 < l) (hL : 0 < L) (hp : 1 ≤ p) (hq : p ≤ powerMax l L) :
    l / 2 ≤ p * l - (p - 1) * L := by
  have h : p - 1 ≤ l / (2 * L) :=
    (sub_le_iff_le_add'.mpr hq).trans (min_le_right _ _)
  have h' := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp h
  linarith only [h',mul_le_mul_of_nonneg_right hp hl.le]

theorem powerDensity_eq_exp {V : Configuration N} (hp : 0 < P V) (hg : 0 < G V) (p : ℝ) :
    powerDensity P G p V = exp (p * log (P V) - (p - 1) * log (G V)) := by
  rw [powerDensity,Real.rpow_def_of_pos (div_pos hp hg),log_div hp.ne' hg.ne']
  rw [show p * log (P V) - (p - 1) * log (G V) =
    log (G V) + (log (P V) - log (G V)) * p by ring,exp_add,exp_log hg]

theorem PowerEnvelope.log_bounds (hP : PowerEnvelope l L P) :
    ∀ᵐ V ∂volume, -L * energy V ≤ log (P V) ∧ log (P V) ≤ L * N - l * energy V := by
  filter_upwards [hP.bounds,hP.pos] with V hv hpos
  exact ⟨(le_log_iff_exp_le hpos).mpr hv.1,(log_le_iff_le_exp hpos).mpr hv.2⟩

theorem PowerEnvelope.power_upper (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hp : 1 ≤ p) (hq : p ≤ powerMax l L) :
    ∀ᵐ V ∂volume, powerDensity P G p V ≤ exp (2 * L * N - (l / 2) * energy V) := by
  have h₂ := hq.trans (powerMax_le_two l L)
  have hp' := zero_le_one.trans hp
  filter_upwards [hP.pos,hG.pos,hP.log_bounds,hG.log_bounds] with V h₁ h₃ h₄ h₅
  rw [powerDensity_eq_exp h₁ h₃,exp_le_exp]
  have he : 0 ≤ energy V := (Nat.cast_nonneg _).trans (energy_ge_count V)
  linarith only [mul_le_mul_of_nonneg_left h₄.2 hp',
    mul_le_mul_of_nonneg_left h₅.1 (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_right (powerMax_decay hl hL hp hq) he,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L * N by positivity)]

theorem PowerEnvelope.ratio_bounds (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) :
    ∀ᵐ V ∂volume, |log (P V / G V)| ≤ 2 * L * energy V := by
  filter_upwards [hP.pos,hG.pos,hP.log_bounds,hG.log_bounds] with V h₁ h₂ h₃ h₄
  have ha := mul_le_mul_of_nonneg_left (energy_ge_count V) hL.le
  have hb := mul_nonneg hl.le ((Nat.cast_nonneg _).trans (energy_ge_count V))
  rw [log_div h₁.ne' h₂.ne',abs_le]
  constructor <;> linarith only [ha,hb,h₃.1,h₃.2,h₄.1,h₄.2]

end FengWangKac.Sharp
