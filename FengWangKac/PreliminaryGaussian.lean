import FengWangKac.FiniteMoment
import FengWangKac.MomentQuadraticGaussian
import FengWangKac.PreliminaryEstimates

/-!
# A Gaussian upper bound independent of the initial derivatives

Up to time one a growing Gaussian gives quadratic decay. From time
one the delayed gradient estimate and a moment of order seventeen
give the same power by interpolation. A stationary exterior barrier
then turns the uniform power bound into a uniform Gaussian.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.LocalLandauInputs

variable {L : ℝ}

private theorem gaussian_to_two {B β : ℝ} (hB : 0 < B) (hβ : 0 < β) (v : Velocity) :
    B * exp (-β * ‖v‖ ^ 2) ≤ (B * exp β / β) / bracket v ^ 2 := by
  have hb := bracket_pos v
  rw [le_div_iff₀ (by positivity), le_div_iff₀ hβ, neg_mul, exp_neg]
  have he := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (β * bracket v ^ 2))
  calc
    _ = B * (exp (β * ‖v‖ ^ 2))⁻¹ * (β * bracket v ^ 2) := by ring
    _ ≤ B * (exp (β * ‖v‖ ^ 2))⁻¹ * exp (β * bracket v ^ 2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = B * exp β := by
      rw [bracket_sq,mul_add,mul_one,exp_add]
      field_simp

theorem quadratic_ceiling_basic (H I : ℝ) (hL : 0 < L) :
    ∃ P > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ ≤ H → a.I₀ ≤ I → a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ 2 := by
  obtain ⟨K,hK,hk⟩ := uniform_density_basic H I hL
  obtain ⟨M,hM,hm⟩ := uniform_moment_basic H I hL (by decide : 2 ≤ 17)
  obtain ⟨c,hc,hl⟩ := diffusion_lower_basic H
  obtain ⟨G,hG,hg⟩ := fisher_gradient_estimate_from 1 0 zero_le_one
    (FisherCoefficient.upper_pos (|I| + 1)) hc
  obtain ⟨P,hP,hp⟩ := decay_of_cubic_gradient 8 hK
    (by positivity : 0 < G * max 1 K * √(max 1 K)) hM
  let β := 1 / L
  let C := FiniteMoment.coefficient K M
  let r := 4 * β ^ 2 * C + 8 * π * K
  have hβ : 0 < β := by unfold β; positivity
  have hC : 0 < C := FiniteMoment.coefficient_pos hK hM
  have hr : 0 < r := by unfold r; positivity
  refine ⟨max (L * exp r * exp β / β) P,hP.trans_le (le_max_right _ _),?_⟩
  intro a hH hI h₀ u h t ht v
  have hd := hk hH hI h₀ u h
  have hi := hm hH hI h₀ u h
  obtain ⟨σ,hs⟩ := h.classical
  rcases le_total t 1 with ht₁ | ht₁
  · have hu (s) (hs' : 0 < s) (w) :=
      FiniteMoment.radial_trace hK (by decide : 4 ≤ 17) (hs.nonneg s hs'.le)
        (hd s hs'.le) (hi s hs'.le).1 (hi s hs'.le).2 w _ (hs.factor s hs' w)
    have hinit (w : Velocity) : u 0 w ≤ L * exp (-β * ‖w‖ ^ 2) := by
      rw [show -β * ‖w‖ ^ 2 = -‖w‖ ^ 2 / L by unfold β; ring,← h₀]
      exact h.initial.gaussian w
    have htime : L * exp (r*t) ≤ L * exp r := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_of_le_one_right hr.le ht₁)) hL.le
    exact (FiniteMoment.comparison hs hK hC hL hβ hd hinit hu t ht v).trans
      ((mul_le_mul_of_nonneg_right htime (exp_pos _).le).trans
        ((gaussian_to_two (mul_pos hL (exp_pos r)) hβ v).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))
  · have hg' := hg _ (le_max_left 1 K) t u σ (by norm_num) hs h.smooth
      h.absolute_gradient_continuous (fun s hs _ w => (hd s hs w).trans (le_max_right _ _))
      (fun s hs' => h.fisher_coefficients hs' (h.fisher_basic hI s hs') (hl hH u h s hs'))
      t ht₁ le_rfl
    have hu := hp _ (hs.nonneg t ht) (hd t ht) (h.differentiable_nonneg_time t ht)
      hg' (hi t ht).1 (hi t ht).2 v
    rw [show (↑(8:ℕ):ℝ) / 4 = ↑(2:ℕ) by norm_num, Real.rpow_natCast] at hu
    exact hu.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem uniform_gaussian_upper_basic (H I : ℝ) (hL : 0 < L) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ {a : InitialBounds}, a.H₀ ≤ H → a.I₀ ≤ I → a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (-α * ‖v‖ ^ 2) := by
  obtain ⟨K,hK,hk⟩ := uniform_density_basic H I hL
  obtain ⟨M,hM,hm⟩ := uniform_moment_basic H I hL (by decide : 2 ≤ 14)
  obtain ⟨P,hP,hp⟩ := quadratic_ceiling_basic H I hL
  obtain ⟨C,hC,c,hc,hq⟩ := moment_radial_trace hK hM (by decide : 5 ≤ 14)
  obtain ⟨A,hA,α,hα,hg⟩ := gaussian_upper_of_superlinear_basic hL
    (by norm_num : 1 < (↑(2:ℕ):ℝ)) hP hC hc
  refine ⟨A,hA,α,hα,?_⟩
  intro a hH hI h₀ u h
  obtain ⟨σ,hs⟩ := h.classical
  have hu := hk hH hI h₀ u h
  have hi := hm hH hI h₀ u h
  have hcoeff (t : ℝ) (ht : 0 < t) (v : Velocity) :=
    hq _ (hs.nonneg t ht.le) (h.mass t ht.le) (hu t ht.le)
      (hi t ht.le).1 (hi t ht.le).2 v (σ t v) (hs.factor t ht v)
  refine hg u σ (by rw [← h₀]; exact h.initial.gaussian) hs ?_
    (fun t ht v => (hcoeff t ht v).2) (fun t ht v => (hcoeff t ht v).1)
  simpa only [Real.rpow_natCast] using hp hH hI h₀ u h

end FengWangKac.LocalLandauInputs
