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

theorem Reference.smooth_profiles (d : Reference l L U H u)
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) (T : ℝ) :
    PowerProfiles F (fun t => tensorDensity (smooth h (u t)))
      (smoothPowerLower l L) (smoothPowerUpper l L) T := by
  have g := d.smoothed hh hh' 0 le_rfl
  refine ⟨fun _ ht => solution_envelope g.lower g.upper g.profile
    g.diff.continuous hn hF h₀ ht.1,?_,h₀⟩
  intro t ht
  have r := d.smoothed hh hh' t ht.1
  exact product_envelope r.lower r.upper r.profile r.diff.continuous N

theorem Reference.smooth_scores (d : Reference l L U H u)
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) :
    ∃ A, PowerScores F A (smoothPowerLower l L) (smoothPowerUpper l L) := by
  have g := d.smoothed hh hh' 0 le_rfl
  exact tensor_scores g.lower g.upper g.profile (g.regular.of_le (by simp)) g.flux hn hF h₀

theorem Reference.profiles (d : Reference l L U H u) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (u 0)) (T : ℝ) :
    PowerProfiles F (fun t => tensorDensity (u t)) (min l 1) (envelopeCost l L) T :=
  ⟨fun _ ht => solution_envelope d.lower d.upper (d.profile 0 le_rfl)
    (d.diff 0 le_rfl).continuous hn hF h₀ ht.1,
    fun t ht => product_envelope d.lower d.upper (d.profile t ht.1)
      (d.diff t ht.1).continuous N,h₀⟩

theorem Reference.scores (d : Reference l L U H u) (hn : 0 < N) (hF : IsWeakKacSolution F)
    (h₀ : F 0 =ᵐ[volume] tensorDensity (u 0)) :
    ∃ A, PowerScores F A (min l 1) (envelopeCost l L) := by
  have g := d.profile 0 le_rfl
  have hlog : ContDiff ℝ 1 (logDensity (u 0)) := by
    refine contDiff_one_iff_fderiv.mpr ⟨(d.diff 0 le_rfl).log (fun v => (g.pos v).ne'), ?_⟩
    simpa only [Function.comp_def,logGradient,gradient,LinearIsometryEquiv.apply_symm_apply]
      using (toDual ℝ Velocity).continuous.comp (d.flux 0 le_rfl).diff.continuous
  have hc : ContDiff ℝ 1 (u 0) := by simpa only [logDensity,exp_log (g.pos _)] using hlog.exp
  exact tensor_scores d.lower d.upper g hc (d.flux 0 le_rfl) hn hF h₀

end FengWangKac.Sharp
