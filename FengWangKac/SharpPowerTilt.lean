import FengWangKac.SharpTailTilt

/-!
# Entropy identity and tangent estimates for the normalized tilt

A supporting line for the exponential, applied to the log ratio of two
normalized tilts, yields the supporting line of the logarithmic moment.
This proof does not require interchanging integration and differentiation.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L B p q : ℝ}

def tiltSlope (P G : Configuration N → ℝ) (B p : ℝ) :=
  ∫ V, log (P V / G V) * truncatedTilt P G B p V

theorem PowerEnvelope.tilt_entropy (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hz : 0 < truncatedPower P G B p) :
    (∫ V, entropyDensity (truncatedTilt P G B p) G V) =
      p * tiltSlope P G B p - log (truncatedPower P G B p) := by
  rw [integral_congr_ae (hP.tilt_entropy_density hG hz)]
  simp only [sub_mul,mul_assoc]
  rw [integral_sub ((hP.tilt_log_integrable hG hl hL hz).const_mul _)
    ((tilt_integrable hz).const_mul _),integral_const_mul,integral_const_mul,
    tilt_mass hz,mul_one]
  rfl

private theorem tilt_exp_eq {V : Configuration N} (hv : 0 < P V) (hw : 0 < G V)
    (hp : 0 < truncatedPower P G B p) (hq : 0 < truncatedPower P G B q) :
    exp ((q - p) * log (P V / G V) +
      (log (truncatedPower P G B p) - log (truncatedPower P G B q))) *
      truncatedTilt P G B p V = truncatedTilt P G B q V := by
  by_cases hs : V ∈ lowEnergy B N
  · have hx := div_pos hv hw
    rw [exp_add,exp_sub,exp_log hp,exp_log hq,mul_comm (q-p),← rpow_def_of_pos hx,
      truncatedTilt,truncatedTilt,indicator_of_mem hs,indicator_of_mem hs,
      powerDensity,powerDensity,rpow_sub hx]
    field_simp
  simp [truncatedTilt,hs]

theorem PowerEnvelope.tilt_supporting_line (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hp : 0 < truncatedPower P G B p)
    (hq : 0 < truncatedPower P G B q) :
    log (truncatedPower P G B p) + (q - p) * tiltSlope P G B p ≤
      log (truncatedPower P G B q) := by
  let c := log (truncatedPower P G B p) - log (truncatedPower P G B q)
  have hineq : ∀ᵐ V ∂volume, (q - p) * (log (P V / G V) * truncatedTilt P G B p V) +
      (c + 1) * truncatedTilt P G B p V ≤ truncatedTilt P G B q V := by
    filter_upwards [hP.pos,hG.pos,hP.tilt_nonneg hG hp] with V hv hw hn
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right
      (add_one_le_exp ((q - p) * log (P V / G V) + c)) hn).trans_eq (tilt_exp_eq hv hw hp hq))
    exact le_of_eq (by ring)
  have h₁ := (hP.tilt_log_integrable hG hl hL hp).const_mul (q - p)
  have h₂ := (tilt_integrable hp).const_mul (c + 1)
  have h := integral_mono_ae (h₁.add h₂) (tilt_integrable hq) hineq
  simp only [Pi.add_apply] at h
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,tilt_mass hp,tilt_mass hq] at h
  unfold c at h
  unfold tiltSlope
  linarith only [h]

theorem PowerEnvelope.log_truncatedPower_convex
    (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) {p₀ : ℝ}
    (hz : ∀ p ∈ Icc 1 p₀, 0 < truncatedPower P G B p) :
    ConvexOn ℝ (Icc 1 p₀) (fun p => log (truncatedPower P G B p)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro p hp q hq a b ha hb he
  have hs : a • p + b • q ∈ Icc 1 p₀ := convex_Icc (𝕜 := ℝ) _ _ hp hq ha hb he
  have h₁ := mul_le_mul_of_nonneg_left
    (hP.tilt_supporting_line hG hl hL (hz _ hs) (hz _ hp)) ha
  have h₂ := mul_le_mul_of_nonneg_left
    (hP.tilt_supporting_line hG hl hL (hz _ hs) (hz _ hq)) hb
  have h₃ := congrArg (fun x => x * (log (truncatedPower P G B (a • p + b • q)) -
    (a • p + b • q) * tiltSlope P G B (a • p + b • q))) he
  simp only [smul_eq_mul] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end FengWangKac.Sharp
