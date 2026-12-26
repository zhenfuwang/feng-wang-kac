import FengWangKac.SectionSixComparison

/-!
# The three-tail inequality in Lemma 6.2

The direct entropy dissipation estimate gives an exponentially small
error. Rescaling the free radius puts that error below the Maxwellian
tail, while a uniform logarithmic bound controls the negative part of
the ordinary entropy tail. This recovers the precise three integrals
in the paper, without invoking a separate coercivity theorem.
-/

noncomputable section
open MeasureTheory Real Set Metric
open scoped ContDiff

namespace FengWangKac.SectionSix

variable {d l L R : ℝ} {f : Velocity → ℝ}

def tailFactor : ℝ := (π * 4 / 3) * maxwellianScale⁻¹ * exp (-4)

theorem tailFactor_pos : 0 < tailFactor := by
  have := maxwellianScale_pos
  unfold tailFactor
  positivity

/-- A translated unit ball contained in the tail gives a Gaussian lower bound. -/
theorem maxwellian_tail_lower (hR : 0 < R) :
    tailFactor * exp (-(R ^ 2)) ≤ ∫ v in relaxationTail R, maxwellian v := by
  let x : Velocity := (R + 1) • EuclideanSpace.single 0 (1:ℝ)
  have hx : ‖x‖ = R+1 := by
    simp [x,norm_smul,abs_of_pos (show 0 < R+1 by positivity)]
  have hs : closedBall x 1 ⊆ relaxationTail R := by
    intro v hv
    have hd := mem_closedBall.mp hv
    rw [dist_comm, dist_eq_norm] at hd
    refine le_trans ?_ (norm_le_bracket v)
    linarith only [hx,hd,norm_sub_norm_le x v]
  have hb : volume.real (closedBall x 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3), one_pow, one_mul]
  refine le_trans ?_ (setIntegral_mono_set integrable_maxwellian.integrableOn
    (ae_of_all _ fun v => (maxwellian_pos v).le) (Filter.Eventually.of_forall hs))
  rw [tailFactor,← hb,mul_assoc,mul_assoc,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const (isCompact_closedBall x 1).measure_ne_top)
    integrable_maxwellian.integrableOn measurableSet_closedBall ?_
  intro v hv
  have hd := mem_closedBall.mp hv
  rw [dist_eq_norm] at hd
  have hu : ‖v‖ ≤ R+2 := by linarith only [hd,hx,norm_sub_norm_le v x]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr maxwellianScale_pos).le
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, sq_nonneg (R-2)]

private theorem entropy_tail_lower (hp : GaussianProfile l L f) (hl : 0 < l) (hL : 0 < L)
    (hR : 0 < R) {C : ℝ} (hC : logProfileBound l L ≤ C) :
    0 ≤ (∫ v in relaxationTail R, f v * log (f v)) +
      C * (∫ v in relaxationTail R, bracket v ^ 2 * f v) := by
  have e := hp.exponentialEnergy hl hL
  rw [← integral_const_mul, ← integral_add (hp.tail_entropy hl hL e hR).1.integrableOn
    (e.second_moment.1.const_mul C).integrableOn]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (hp.abs_log_le hl hL)] with v hv
  rw [mul_comm (f v),← mul_assoc,← add_mul]
  exact mul_nonneg (neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans
    (hv.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))))) (hp.pos v).le

/-- A radius rescaling recovers the three-tail inequality from the direct
Gaussian estimate. The constants are uniform over the Gaussian class. -/
theorem three_tail_of_gaussian {A : ℝ} (hd : 0 < d) (hl : 0 < l) (hL : 0 < L) :
    ∃ k > (0:ℝ), ∃ C > (0:ℝ), ∀ f, GaussianProfile l L f →
      (∀ R : ℝ, 0 < R →
        d / R ^ 3 * (velocityEntropy f maxwellian - A * exp (-d * R ^ 2)) ≤
          landauEntropyDissipation f) → CarrapatosoBound k C f := by
  let C := max (logProfileBound l L) (A / tailFactor)
  have hC : 0 < C := (logProfileBound_pos l hL).trans_le (le_max_left _ _)
  refine ⟨d * (√d)^3, by positivity, C, hC, ?_⟩
  intro f hp hD R hR
  have h := hD (R / √d) (by positivity)
  have he : -d * (R / √d) ^ 2 = -(R ^ 2) := by
    rw [div_pow,Real.sq_sqrt hd.le]
    field_simp
  rw [he, div_pow, div_div_eq_mul_div] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
  unfold relaxationError
  refine le_trans ?_ (le_add_of_nonneg_left (entropy_tail_lower hp hl hL hR
    (show logProfileBound l L ≤ C from le_max_left _ _)))
  calc
    _ ≤ C * tailFactor * exp (-(R ^ 2)) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ tailFactor_pos).mp (le_max_right _ _)) (exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (maxwellian_tail_lower hR) hC.le

/-- The three-tail lower bound holds at every positive time with constants
depending only on the first four parameters of the initial data. -/
theorem three_tail {L J : ℝ} (H I : ℝ) (hL : 0 < L) (hJ : 0 < J) :
    ∃ k > (0:ℝ), ∃ C > (0:ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∀ u, InitialDensity a (u 0) → IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, u t v) = 1) → LocallyBoundedFisher u →
      ∀ t, 0 < t → CarrapatosoBound k C (u t) := by
  obtain ⟨A,_,d,hd,_,_,_,_,he⟩ := equilibrium H I hL hJ
  obtain ⟨l,hl,U,hU,hp⟩ := LocalLandauInputs.uniform_profile_first H I hL hJ
  obtain ⟨k,hk,C,hC,hb⟩ := three_tail_of_gaussian (A := A) hd hl hU
  refine ⟨k,hk,C,hC,?_⟩
  intro a hH hI h₀ h₁ u hi hu hs hm hF t ht
  obtain ⟨σ,h⟩ := hu.exists_frame
  have hf := (h.upper_trace hi hs (h.local_norms_of_mass_fisher hi hs hm hF)).local_inputs
  exact hb (u t) (hp hH hI h₀ h₁ u hf t ht.le)
    ((he hH hI h₀ h₁ u hi hu hs hm hF).dissipation t ht)

end FengWangKac.SectionSix
