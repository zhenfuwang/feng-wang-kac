import FengWangKac.InitialSecondComparison
import FengWangKac.InitialSecondProfile
import FengWangKac.InitialSecondOperator

/-!
# Local bound on the normalized Hessian through positive times

The affine residual controls the first derivative relative to a
fixed initial slope. Its dissipation absorbs the uncut Hessian error.
The density-weighted Hessian vanishes outside a fixed ball, where
the quadratic barrier already bounds the residual term. Neither
continuity nor an initial trace for the Hessian is required.
-/

noncomputable section
open Set Real Metric
open scoped ContDiff

namespace FengWangKac
open Bernstein Higher Moment InitialBernstein

namespace InitialSecond

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {a : InitialBounds} {l L G R C c J d : ℝ}

private theorem lower_evolution (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hL : 0 < L) (hR : 1 ≤ R) (hc : 0 < c) (hd : 0 < d) (hj : 0 < J)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, u t v ≤ L)
    (hlo : ∀ t ∈ Ioc (0:ℝ) 1, ∀ v, ‖v‖ ≤ 2*R → d ≤ u t v)
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, Coefficients (u t) C c)
    (hres : ∀ t ∈ Ioc (0:ℝ) 1, ∀ y, ‖y‖ ≤ R → ∀ v,
      residualEnergy u y t v ∈ Icc 0 (J * (‖v-y‖^2 + t))) :
    ∃ D ≥ (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ y, ‖y‖ ≤ R → ∀ v, ‖v‖ ≤ 2*R →
      scoreOperator (σ t v) 0 (residualEnergy u y) t v ≤ -(c*d^2) * uncut u t v + D := by
  have hr := zero_lt_one.trans_le hR
  have he : 0 ≤ mainError C c (2*L) := by unfold mainError; positivity
  have hf : 0 ≤ source a L := by unfold source; positivity
  refine ⟨mainError C c (2*L) * (2*R+1)^3 * (J*((3*R)^2+1)) + source a L,by positivity,?_⟩
  intro t ht y hy v hv
  have hdist := (norm_sub_le v y).trans (show ‖v‖+‖y‖ ≤ 3*R by linarith only [hy,hv])
  have hx := (hres t ht y hy v).2.trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hdist 2) ht.2) hj.le)
  refine (residual_operator_bound hi h hs hc ht.1 (ha t ht) y v hd
    (hlo t ht v hv) (hu t ⟨ht.1.le,ht.2⟩ v)).trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (bracket_pos _).le (bracket_bound hv) _) he) hx (hres t ht y hy v).1 (by positivity)

private theorem top_bound (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) (hR : 1 ≤ R)
    (hg : ∀ t, 0 ≤ t → t ≤ 1 → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → t ≤ 1 → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, u t v ≤ L)
    (hd : 0 < d) (hlo : ∀ t ∈ Ioc (0:ℝ) 1, ∀ v, ‖v‖ ≤ 2*R → d ≤ u t v) :
    ∃ A > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ y, ‖y‖ ≤ R → top (bernsteinCutoff R) u t y ≤ A := by
  obtain ⟨C,hC,c,hc,hcoeff⟩ := coefficients hl hL
  have ha (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :=
    hcoeff (u t) (h.space t ht.1).continuous (hg t ht.1.le ht.2)
  have ha₁ (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) := (ha t ht).1
  have hσ (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (v p : Velocity) :
      frameQuadratic (σ t v) p ≤ C / bracket v * ‖p‖^2 := by
    rw [h.factor t ht.1]
    exact (ha t ht).2 v p
  obtain ⟨J,hJ,hres⟩ := residual_bound hi h hs hR hL hC hc hG hu ha₁ hp hgrad
  obtain ⟨D,hD,hlow⟩ := lower_evolution h hi hs hL hR hc hd hJ hu hlo ha₁ hres
  obtain ⟨M,hM,htop⟩ := top_evolution h hs hl hL hG hC hR hg hgrad hu hσ
  obtain ⟨A,hA,hb⟩ := comparison hL hM hC (mul_pos hc (pow_pos hd 2)) hD hJ.le
  refine ⟨A,hA,?_⟩
  intro T hT y hy
  let χ := bernsteinCutoff R
  have hχ : ContDiff ℝ ∞ χ := bernsteinCutoff_smooth R
  have hzero (t : ℝ) (v : Velocity) (hv : 2*R < ‖v‖) : top χ u t v = 0 := by
    have he : χ v = 0 := by
      by_contra hne
      have hm := bernsteinCutoff_support (zero_lt_one.trans_le hR)
        (show v ∈ Function.support (bernsteinCutoff R) from hne)
      rw [Metric.mem_closedBall,dist_zero_right] at hm
      exact hv.not_ge hm
    rw [top_eq,he,zero_mul,mul_zero]
  have ht' (t : ℝ) (ht : t ∈ Ioc 0 T) : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hT.2⟩
  have hv := residual_smooth hs y
  have hv' : ContinuousOn (Function.uncurry (residualEnergy u y)) (Ioi 0 ×ˢ univ) :=
    (smooth_joint_gradient hv).continuousOn.norm.pow 2
  refine hb hT.1 hT.2 y σ (top χ u) (residualEnergy u y) (uncut u)
    (top_continuous hχ hs hp) hv' ?_ ?_ ⟨2*R,fun t _ => hzero t⟩ ?_
    (fun t ht => hres t (ht' t ht) y hy) ?_
  · intro t ht
    have hf : ContDiff ℝ ∞ (residual u y t) := smooth_space hv ht
    have h₂ : (1+1 : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
    exact ⟨(h.space t ht).mul (weighted_regular hχ h hs ht (hp t ht)).1,
      ((smooth_gradient hf).norm_sq ℝ).of_le h₂⟩
  · intro t ht v
    exact ⟨(h.time t ht v).mul ((weighted_regular hχ h hs ht (hp t ht)).2 v),
      (time_gradient_diff hv ht v).hasDerivAt.norm_sq.differentiableAt⟩
  · intro t ht v hz
    have he : ‖v‖ ≤ 2*R := le_of_not_gt (fun he => hz.ne' (hzero t v he))
    obtain ⟨hw,hw'⟩ := htop t (ht' t ht) v hz
    exact ⟨uncut_nonneg _ _ _,hw,hw',hlow t (ht' t ht) y hy v he⟩
  · intro t ht v p
    rw [h.factor t ht.1]
    exact (ha₁ t (ht' t ht)).upper v p

end InitialSecond

/-- Bounded normalized Hessian on each fixed ball, uniformly down
to time zero. The constant may depend on the radius. -/
theorem local_hessian_ratio_bound {l L G : ℝ} {u : ℝ → Velocity → ℝ}
    {σ : ℝ → Velocity → DiffusionFrame} {a : InitialBounds}
    (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G)
    (hg : ∀ t, 0 ≤ t → t ≤ 1 → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → t ≤ 1 → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (R : ℝ) :
    ∃ K > (0:ℝ), ∀ t, 0 < t → t ≤ 1 → ∀ v, ‖v‖ ≤ R → hessianRatio (u t) v ≤ K := by
  let r := max 1 R
  have hr : 1 ≤ r := le_max_left _ _
  have hr' := zero_lt_one.trans_le hr
  let d := l * exp (-L * (2*r)^2)
  have hd : 0 < d := by unfold d; positivity
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : Velocity) : u t v ≤ L := by
    have hc : Continuous (u t) := by
      rcases ht.1.eq_or_lt with rfl | ht'
      · exact hi.continuous
      exact (h.space t ht').continuous
    refine ((hg t ht.1 ht.2).pointwise_bounds hc v).2.trans
      (mul_le_of_le_one_right hL.le (exp_le_one_iff.mpr ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (sq_nonneg _)
  have hlo (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (v : Velocity) (hv : ‖v‖ ≤ 2*r) : d ≤ u t v := by
    refine le_trans ?_ ((hg t ht.1.le ht.2).pointwise_bounds (h.space t ht.1).continuous v).1
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        (neg_nonpos.mpr hL.le))) hl.le
  obtain ⟨A,hA,hb⟩ := InitialSecond.top_bound h hi hs hp hl hL hG hr hg hgrad hu hd hlo
  refine ⟨A/d * (r+1)^4,by positivity,?_⟩
  intro t ht ht' v hv
  have hv' : ‖v‖ ≤ r := hv.trans (le_max_right _ _)
  have htop := hb t ⟨ht,ht'⟩ v hv'
  rw [InitialSecond.top_eq,bernsteinCutoff_one hr' hv',one_mul] at htop
  have hcut : InitialSecond.uncut u t v ≤ A/d := by
    rw [le_div_iff₀' hd]
    exact (mul_le_mul_of_nonneg_right (hlo t ⟨ht,ht'⟩ v
      (hv'.trans (by linarith only [hr]))) (InitialSecond.uncut_nonneg u t v)).trans htop
  exact ((div_le_iff₀ (pow_pos (bracket_pos v) 4)).mp hcut).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos _).le
      (InitialSecond.bracket_bound hv') _) (by positivity))

end FengWangKac
