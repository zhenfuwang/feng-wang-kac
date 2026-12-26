import FengWangKac.InitialSecondDissipation
import FengWangKac.InitialBernsteinBound
import FengWangKac.LandauDerivativeBernsteinBounds

/-!
# Initial residual control and diffusion bounds

Near the center, the first Bernstein estimate and the initial
curvature control bound the gradient difference. Farther away the
linear score bound alone suffices. The resulting constant is uniform
as the center varies over a prescribed velocity ball.
-/

noncomputable section
open Set Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.InitialSecond
open Bernstein InitialBernstein Moment

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {a : InitialBounds} {l L R G C c : ℝ}

theorem bracket_bound {v : Velocity} (hv : ‖v‖ ≤ R) : bracket v ≤ R + 1 := by
  have h := bracket_le_dist_add v 0
  rw [sub_zero,show bracket 0 = 1 by simp [bracket]] at h
  exact h.trans (add_le_add hv le_rfl)

theorem coefficients (hl : 0 < l) (hL : 0 < L) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f, Continuous f → GaussianProfile l L f →
      Coefficients f C c ∧ (∀ v p, landauQuadratic f v p ≤ C / bracket v * ‖p‖^2) := by
  obtain ⟨A,hA,c,hc,ha⟩ := landau_anisotropic_of_gaussian hL hl
  obtain ⟨B,hB,hb⟩ := landau_derivative_upper L l hL hl
  refine ⟨max A B,by positivity,c,hc,?_⟩
  intro f hf hg
  have hn := fun v => (hg.pos v).le
  have h := ha f hn hg.mass hg.upper
  have hu (v p : Velocity) : landauQuadratic f v p ≤ max A B / bracket v * ‖p‖^2 := by
    have hv := bracket_pos v
    have he : ‖p‖^2 + ‖cross v p‖^2 ≤ bracket v^2 * ‖p‖^2 := by
      rw [bracket_sq,cross_norm_sq]
      linarith only [sq_nonneg (⟪v,p⟫_ℝ)]
    refine (h.upper v p).trans ?_
    have hi := mul_le_mul (le_max_left A B) he (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ bracket v ^ 3)).trans_eq
      (by field_simp)
  refine ⟨⟨h.differentiable,?_,?_,?_⟩,hu⟩
  · intro v p
    rw [div_mul_eq_mul_div]
    exact h.isotropic_lower v p
  · intro v p
    exact (hu v p).trans (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (bracket_ge_one v)) (sq_nonneg _))
  · intro v p
    exact (hb f hf.aestronglyMeasurable hn hg.upper v p).2.trans
      (mul_le_mul_of_nonneg_right ((div_le_self hB.le
        (one_le_pow₀ (bracket_ge_one v))).trans (le_max_right _ _)) (sq_nonneg _))

private theorem gradient_initial_lipschitz (hi : InitialDensity a (u 0)) (v y : Velocity) :
    ‖gradient (u 0) v - gradient (u 0) y‖ ≤ curvatureBound a * ‖v-y‖ :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => initial_gradient_diff hi w) (fun w _ => curvature_bound hi w)
    (mem_univ y) (mem_univ v)

theorem residual_bound (hi : InitialDensity a (u 0)) (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hR : 1 ≤ R) (hL : 0 < L) (hC : 0 < C) (hc : 0 < c) (hG : 0 ≤ G)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, u t v ≤ L)
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, Coefficients (u t) C c)
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hg : ∀ t, 0 ≤ t → t ≤ 1 → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) :
    ∃ J > (0 : ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ y, ‖y‖ ≤ R → ∀ v,
      residualEnergy u y t v ∈ Icc 0 (J * (‖v-y‖^2 + t)) := by
  obtain ⟨A,hA,hb⟩ := gradient_difference_bound a hL hC hc
  have hr := zero_lt_one.trans_le hR
  let Q := 2 * A * (R+2)^6
  let F := L * (G * (R+2)) + slopeBound a
  have hF := slopeBound_pos a
  have hQ : 0 < Q := by unfold Q; positivity
  let J := max (max Q (2 * curvatureBound a ^ 2)) (F ^ 2)
  have hj : Q ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have hJ := hQ.trans_le hj
  refine ⟨J,hJ,?_⟩
  intro t ht y hy v
  have hd := (h.space t ht.1).differentiable (by simp)
  rw [residualEnergy,gradientSquare,residual_gradient hd]
  refine ⟨sq_nonneg _,?_⟩
  rcases le_total ‖v-y‖ 1 with hn | hf
  · have he : bracket v ≤ R+2 := by
      linarith only [bracket_le_dist_add v y,hn,bracket_bound hy]
    have ht' := ht.1
    have h₁ := (hb u σ hi h hs t ht.1 ht.2
      (fun s hs => hu s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun s hs => ha s ⟨hs.1,hs.2.trans ht.2⟩) v).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos _).le he 6) (by positivity))
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (gradient_initial_lipschitz hi v y) 2
    have h₃ := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le_norm_sub_add_norm_sub (gradient (u t) v) (gradient (u 0) v)
        (gradient (u 0) y)) 2
    have h₄ : 2 * curvatureBound a^2 ≤ J := (le_max_right _ _).trans (le_max_left _ _)
    unfold Q at hj
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hj ht'.le,
      mul_le_mul_of_nonneg_right h₄ (sq_nonneg ‖v-y‖),
      sq_nonneg (‖gradient (u t) v - gradient (u 0) v‖ - ‖gradient (u 0) v - gradient (u 0) y‖)]
  · have he : bracket v ≤ (R+2)*‖v-y‖ := by
      linarith only [bracket_le_dist_add v y,bracket_bound hy,
        le_mul_of_one_le_right (show 0 ≤ R+1 by positivity) hf]
    have hb' : ‖gradient (u t) v‖ ≤ L * (G * ((R+2)*‖v-y‖)) := by
      rw [gradient_eq_density_smul_logGradient hd (hp t ht.1),norm_smul,
        Real.norm_of_nonneg (hp t ht.1 _).le]
      exact mul_le_mul (hu t ⟨ht.1.le,ht.2⟩ v) ((hg t ht.1.le ht.2 v).trans
        (mul_le_mul_of_nonneg_left he hG)) (norm_nonneg _) hL.le
    have hle : ‖gradient (u t) v - gradient (u 0) y‖ ≤ F * ‖v-y‖ := by
      refine (norm_sub_le _ _).trans ?_
      unfold F
      linarith only [hb',(slope_bound hi y).trans (le_mul_of_one_le_right hF.le hf)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right ht.1.le) (sq_nonneg _) hJ.le

end FengWangKac.InitialSecond
