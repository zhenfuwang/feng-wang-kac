import FengWangKac.SharpTailInputs

/-!
# Power profiles and scores from the two product data
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace
open scoped ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {l L U H h : ℝ} {F : ℝ → Configuration N → ℝ} {u : ℝ → Velocity → ℝ}

def smoothPowerLower (l L : ℝ) := min (lowerScale l L) 1
def smoothPowerUpper (l L : ℝ) := envelopeCost (lowerScale l L) (upperScale l L)

theorem smoothPowerLower_pos (hl : 0 < l) (L : ℝ) : 0 < smoothPowerLower l L :=
  lt_min (by unfold lowerScale; positivity) zero_lt_one

theorem smoothPowerUpper_pos (l : ℝ) (hL : 0 < L) : 0 < smoothPowerUpper l L :=
  zero_lt_one.trans (envelopeCost_gt_one _ (by unfold upperScale; positivity))

theorem PowerData.smooth_profiles (d : PowerData l L U H u)
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) (T : ℝ) :
    PowerProfiles F (fun t => tensorDensity (smooth h (u t)))
      (smoothPowerLower l L) (smoothPowerUpper l L) T := by
  have hl := smoothPowerLower_pos d.lower L
  have hL : 0 < upperScale l L := by
    have := d.upper
    unfold upperScale
    positivity
  have hc (t) (ht : 0 ≤ t) := (smooth_contDiff (d.diff t ht).continuous hh).continuous
  have hp := d.averaged_profile hh hh'
  have hl' : 0 < lowerScale l L := lt_min_iff.mp hl |>.1
  exact ⟨fun _ ht => solution_envelope hl' hL (hp 0 le_rfl) (hc 0 le_rfl) hn hF h₀ ht.1,
    fun t ht => product_envelope hl' hL (hp t ht.1) (hc t ht.1) N,h₀⟩

theorem PowerData.smooth_scores (d : PowerData l L U H u)
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) :
    ∃ A, PowerScores F A (smoothPowerLower l L) (smoothPowerUpper l L) := by
  have hl := d.lower
  have hL := d.upper
  obtain ⟨J,hJ⟩ := d.averaged_initial hh hh'
  exact tensor_scores_of_gradient (by unfold lowerScale; positivity) (by unfold upperScale; positivity)
    (d.averaged_profile hh hh' 0 le_rfl)
    ((smooth_contDiff d.initial.continuous hh).of_le (by simp)) hJ hn hF h₀

theorem PowerData.profiles (d : PowerData l L U H u) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (u 0)) (T : ℝ) :
    PowerProfiles F (fun t => tensorDensity (u t)) (min l 1) (envelopeCost l L) T :=
  ⟨fun _ ht => solution_envelope d.lower d.upper (d.profile 0 le_rfl)
    (d.diff 0 le_rfl).continuous hn hF h₀ ht.1,
    fun t ht => product_envelope d.lower d.upper (d.profile t ht.1)
      (d.diff t ht.1).continuous N,h₀⟩

theorem PowerData.scores (d : PowerData l L U H u) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (u 0)) :
    ∃ A, PowerScores F A (min l 1) (envelopeCost l L) := by
  obtain ⟨J,_,hJ⟩ := d.score
  exact tensor_scores_of_gradient d.lower d.upper (d.profile 0 le_rfl) d.initial hJ hn hF h₀

theorem Reference.smooth_profiles (d : Reference l L U H u)
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) (T : ℝ) :
    PowerProfiles F (fun t => tensorDensity (smooth h (u t)))
      (smoothPowerLower l L) (smoothPowerUpper l L) T :=
  d.powerData.smooth_profiles hh hh' hn hF h₀ T

theorem Reference.smooth_scores (d : Reference l L U H u)
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) :
    ∃ A, PowerScores F A (smoothPowerLower l L) (smoothPowerUpper l L) :=
  d.powerData.smooth_scores hh hh' hn hF h₀

theorem Reference.profiles (d : Reference l L U H u) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (u 0)) (T : ℝ) :
    PowerProfiles F (fun t => tensorDensity (u t)) (min l 1) (envelopeCost l L) T :=
  d.powerData.profiles hn hF h₀ T

theorem Reference.scores (d : Reference l L U H u) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (u 0)) :
    ∃ A, PowerScores F A (min l 1) (envelopeCost l L) :=
  d.powerData.scores hn hF h₀

end FengWangKac.Sharp
