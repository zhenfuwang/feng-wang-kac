import FengWangKac.SharpCommonCurve
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Smoothness in space and time continuity of all spatial derivatives

The uniform Taylor remainder approximates each derivative by a
difference quotient continuous in time. The argument includes time zero.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff NNReal

namespace FengWangKac.Sharp.Common.Curve
open Higher HigherBernstein Bernstein

variable {n : ℕ} {hn : 1 ≤ n} {F : Configuration n → ℝ} {t : ℝ}
  {g : Word → ℝ → Velocity → ℝ}

theorem ordered (h : Curve hn F g) (ht : 0 ≤ t) (I : Word) :
    partialD I (g [] t) = g I t := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext v
    rw [HigherBernstein.cons,ih,D,(h.derivative I ht v).fderiv,linear_basis]

theorem smooth (h : Curve hn F g) (ht : 0 ≤ t) (I : Word) :
    ContDiff ℝ ∞ (g I t) := by
  apply contDiff_infty.mpr
  intro m
  induction m generalizing I with
  | zero => exact contDiff_zero.mpr (h.cont I ht)
  | succ m ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun v => (h.derivative I ht v).differentiableAt,by simp,?_⟩
    have he : fderiv ℝ (g I t) = fun v =>
        ∑ i, g (i :: I) t v • EuclideanSpace.proj (𝕜 := ℝ) i := by
      funext v
      rw [(h.derivative I ht v).fderiv]
      ext w
      rw [linear_apply,ContinuousLinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [he]
    exact ContDiff.sum fun i _ => (ih _).smul contDiff_const

theorem time (h : Curve hn F g) (h₀ : ∀ v, ContinuousOn (fun t => g [] t v) (Ici 0))
    (I : Word) (v : Velocity) : ContinuousOn (fun t => g I t v) (Ici 0) := by
  induction I generalizing v with
  | nil => exact h₀ v
  | cons i I ih =>
    obtain ⟨K,hK⟩ := h.remainder I
    apply continuousOn_of_uniform_approx_of_continuousOn
    intro u hu
    obtain ⟨ε,hε,hu⟩ := mem_uniformity_dist.mp hu
    let r := min 1 (ε / (K+1:ℝ))
    have hr : 0 < r := by unfold r; positivity
    have hr' : (K:ℝ) * r < ε := by
      have h₁ := (le_div_iff₀ (show (0:ℝ) < K+1 by positivity)).mp (min_le_right 1
        (ε/(K+1:ℝ)))
      change r * (K+1:ℝ) ≤ ε at h₁
      linarith
    let w := r • basis i
    have hw : ‖w‖ = r := by
      rw [show w = r • basis i from rfl,norm_smul,Real.norm_of_nonneg hr.le,norm_basis,mul_one]
    refine ⟨fun t => (g I t (v+w) - g I t v) / r,
      ((ih (v+w)).sub (ih v)).div_const _,fun t ht => hu ?_⟩
    have he := hK t ht w (hw.trans_le (min_le_left _ _)) v
    rw [hw,show w = r • basis i from rfl,map_smul,linear_basis,smul_eq_mul] at he
    rw [Real.dist_eq,abs_sub_comm,div_sub' hr.ne',abs_div,abs_of_pos hr,div_lt_iff₀ hr]
    exact he.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right hr' hr])

theorem joint_cont (h : Curve hn F g) (h₀ : ∀ v, ContinuousOn (fun t => g [] t v) (Ici 0))
    (I : Word) : ContinuousOn (fun z : ℝ × Velocity => g I z.1 z.2) (Ici 0 ×ˢ univ) := by
  obtain ⟨K,hK⟩ := h.lip I
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousOn_iff.mp (h.time h₀ I z.2) z.1 hz.1 _ (half_pos hε)
  refine ⟨min δ (ε/2 / (K+1:ℝ)),by positivity,?_⟩
  intro x hx hd
  rw [Prod.dist_eq] at hd
  obtain ⟨ht,hv⟩ := max_lt_iff.mp hd
  have hu := hb x.1 hx.1 (ht.trans_le (min_le_left _ _))
  have hw := (lt_div_iff₀ (show (0:ℝ) < K+1 by positivity)).mp
    (hv.trans_le (min_le_right _ _))
  have hl := (hK x.1 hx.1).dist_le_mul x.2 z.2
  refine (dist_triangle _ (g I x.1 z.2) _).trans_lt ?_
  linarith only [hu,hl,hw,dist_nonneg (x := x.2) (y := z.2)]

end FengWangKac.Sharp.Common.Curve
