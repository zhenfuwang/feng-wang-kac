import FengWangKac.HigherTraceCoupling
import FengWangKac.HigherConversion
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Spatial difference quotients on the initial cylinder

On a fixed velocity ball the one-sided ratio bound and continuity of
the density bound each pure second partial. Thus forward spatial
differences approximate gradient coordinates uniformly for short times.
-/

noncomputable section
open Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac.HessianRatioTrace
open Bernstein Higher

variable {u : ℝ → Velocity → ℝ} {a : InitialBounds} {I : ℝ}

private theorem mean_direction {f : Velocity → ℝ} (hd : Differentiable ℝ f)
    (v w : Velocity) {h : ℝ} (hh : 0 < h) :
    ∃ r ∈ Ioo 0 h, D w f (v + r • w) = (f (v+h • w) - f v) / h := by
  let g := fun s : ℝ => f (v+s • w)
  have hder (s : ℝ) : HasDerivAt g (D w f (v+s • w)) s := by
    have hline : HasDerivAt (fun r : ℝ => v+r • w) w s := by
      simpa using ((hasDerivAt_id' s).smul_const w).const_add v
    exact (hd _).hasFDerivAt.comp_hasDerivAt s hline
  have hg : Differentiable ℝ g := fun s => (hder s).differentiableAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope g hh hg.continuous.continuousOn hg.differentiableOn
  refine ⟨r,hr,?_⟩
  simpa only [(hder r).deriv, g, zero_smul, add_zero, sub_zero] using he

theorem coordinate_error {f : Velocity → ℝ} (hd : Differentiable ℝ f)
    (hp : ∀ x, 0 < f x) (hg : Differentiable ℝ (logGradient f))
    {C R : ℝ} (hC : 0 ≤ C) (i : Fin 3)
    (hb : ∀ x, ‖x‖ ≤ R+1 → |secondPartial f i i x| ≤ C)
    {v : Velocity} (hv : ‖v‖ ≤ R) {h : ℝ} (hh : h ∈ Ioc 0 1) :
    dist ((f (v+h • basis i) - f v) / h) (D (basis i) f v) ≤ C * h := by
  have he : D (basis i) f = fun x => f x * scoreEntry f i x := by
    funext x
    rw [← gradient_inner, gradient_eq_density_smul_logGradient hd hp, real_inner_smul_left]
    rfl
  have hj : Differentiable ℝ (D (basis i) f) := by
    rw [he]
    exact hd.mul (scoreEntry_diff hg i)
  obtain ⟨s,hs,h₁⟩ := mean_direction hd v (basis i) hh.1
  obtain ⟨r,hr,h₂⟩ := mean_direction hj v (basis i) hs.1
  have hy : ‖v+r • basis i‖ ≤ R+1 := by
    refine (norm_add_le _ _).trans (add_le_add hv ?_)
    rw [norm_smul,Real.norm_of_nonneg hr.1.le,norm_basis,mul_one]
    exact hr.2.le.trans (hs.2.le.trans hh.2)
  rw [← h₁, Real.dist_eq, ← (eq_div_iff hs.1.ne').mp h₂, abs_mul, abs_of_pos hs.1]
  exact mul_le_mul (hb _ hy) hs.2.le hs.1.le hC

theorem local_second_bound (h : HessianRatioTrace u I) (hi : InitialDensity a (u 0))
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (R : ℝ) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc 0 δ, ∀ i j v, ‖v‖ ≤ R →
      |secondPartial (u t) i j v| ≤ C := by
  obtain ⟨δ,hδ,hb⟩ := h R
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := δ)).prod
    (isCompact_closedBall (0 : Velocity) R)).exists_bound_of_continuousOn
      (hc.mono fun _ hz => ⟨hz.1.1,mem_univ _⟩)
  let B := max I (3 * (a.L₂ + a.L₁ ^ 2) ^ 2)
  refine ⟨δ,hδ,√(B * (1+R^2)^2 * M^2),sqrt_nonneg _,?_⟩
  intro t ht i j v hv
  have ht₀ := ht.1
  have hB : hessianRatio (u t) v / bracket v ^ 4 ≤ B := by
    rcases ht₀.eq_or_lt with rfl | ht₀
    · exact (hi.hessianRatio_bound v).trans (le_max_right _ _)
    exact (hb t ht₀ ht.2 v hv).trans (le_max_left _ _)
  have hB' : 0 ≤ B := le_trans (by positivity) (le_max_right _ _)
  have hMv : u t v ≤ M := by
    have hx : v ∈ closedBall (0 : Velocity) R := by
      simpa only [mem_closedBall,dist_zero_right] using hv
    have hm : ‖u t v‖ ≤ M := hM (t,v) ⟨ht,hx⟩
    rwa [Real.norm_of_nonneg (hp _ ht.1 v).le] at hm
  have hbr : bracket v ^ 4 ≤ (1+R^2)^2 := by
    rw [show bracket v ^ 4 = (bracket v ^ 2)^2 by ring, bracket_sq]
    gcongr
  have hbp := bracket_pos v
  have htp := hp t ht.1 v
  rw [div_le_iff₀ (by positivity),hessianRatio,div_le_iff₀ (by positivity)] at hB
  have hs : secondPartial (u t) i j v ^ 2 ≤ hessianSquare (u t) v := by
    exact (Finset.single_le_sum (f := fun k => secondPartial (u t) i k v ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, secondPartial (u t) l k v ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [← Real.sqrt_sq_eq_abs]
  refine sqrt_le_sqrt (hs.trans (hB.trans ?_))
  gcongr

end FengWangKac.HessianRatioTrace
