import FengWangKac.KacFisherPropagationKernel

/-!
# Comparison on every energy sphere

At a maximum on a sphere, each second derivative along a rotation is
nonpositive. The implicit angular step therefore preserves the interval
of values on every sphere, even at the origin.
-/

noncomputable section
open Real Set Filter Finset
open scoped ContDiff InnerProductSpace Matrix

namespace FengWangKac.KacFisherPropagation
open Rotation

private theorem rot_cube (i : Fin 3) (x : Velocity) :
    rot i (rot i (rot i x)) = -rot i x := by
  have h : rot i (rot i x) = x i • axis i - x := by
    have h₁ : (axis i).ofLp ⬝ᵥ x.ofLp = x i := by simp [axis,dotProduct]
    have h₂ : (axis i).ofLp ⬝ᵥ (axis i).ofLp = 1 := by simp [axis,dotProduct]
    apply WithLp.ofLp_injective
    change (axis i).ofLp ⨯₃ ((axis i).ofLp ⨯₃ x.ofLp) = x i • (axis i).ofLp - x.ofLp
    rw [cross_cross_eq_smul_sub_smul',h₁,h₂,one_smul]
  rw [h]
  simp [rot,cross_self_eq_zero]

private def circle (i : Fin 3) (x : Velocity) (t : ℝ) :=
  x + sin t • rot i x + (1 - cos t) • rot i (rot i x)

private theorem circle_zero (i : Fin 3) (x : Velocity) : circle i x 0 = x := by
  simp [circle]

private theorem circle_derivative (i : Fin 3) (x : Velocity) (t : ℝ) :
    HasDerivAt (circle i x) (rot i (circle i x t)) t := by
  have he : rot i (circle i x t) = cos t • rot i x + sin t • rot i (rot i x) := by
    have h := rot_cube i x
    unfold rot at h
    simp only [circle,rot,map_add,map_smul,h]
    module
  rw [he]
  simpa only [neg_neg] using (((hasDerivAt_sin t).smul_const (rot i x)).const_add x).add
    (((hasDerivAt_cos t).const_sub 1).smul_const (rot i (rot i x)))

variable {g : Velocity → ℝ} {x : Velocity} {s h : ℝ}

private theorem along (hg : ContDiff ℝ ∞ g) (i : Fin 3) (x : Velocity) (t : ℝ) :
    HasDerivAt (g ∘ circle i x) (X i g (circle i x t)) t :=
  (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (circle_derivative i x t)

private theorem circle_norm (i : Fin 3) (x : Velocity) (t : ℝ) : ‖circle i x t‖ = ‖x‖ := by
  have hh (u : ℝ) : HasDerivAt (Solid.rad ∘ circle i x) 0 u := by
    simpa only [Solid.X_rad] using along Solid.rad_smooth i x u
  have he := is_const_of_deriv_eq_zero (fun u => (hh u).differentiableAt)
    (fun u => (hh u).deriv) t 0
  simp only [Function.comp_apply,circle_zero,Solid.rad] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

private theorem second_nonpos {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hd : DifferentiableAt ℝ (deriv u) 0) (hm : ∀ r, u r ≤ u 0) :
    deriv (deriv u) 0 ≤ 0 := by
  have hl : IsLocalMax u 0 := Eventually.of_forall hm
  by_contra! hp
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hs (Ioi_mem_nhds hp))
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope u hb hu.continuous.continuousOn hu.differentiableOn
  have h : 0 < slope (deriv u) 0 c := hb' hc
  rw [slope_def_field,hl.deriv_eq_zero,sub_zero,sub_zero] at h
  exact (not_le.mpr h) (div_nonpos_of_nonpos_of_nonneg
    (he.trans_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm b))
      (sub_nonneg.mpr hb.le))) hc.1.le)

theorem lap_at_max (hg : ContDiff ℝ ∞ g) (hm : ∀ y, ‖y‖ = ‖x‖ → g y ≤ g x) : lap g x ≤ 0 := by
  refine sum_nonpos fun i _ => ?_
  have he : deriv (g ∘ circle i x) = (X i g) ∘ circle i x :=
    funext fun t => (along hg i x t).deriv
  have ha := along (X_smooth i hg) i x 0
  have hd : DifferentiableAt ℝ (deriv (g ∘ circle i x)) 0 := by
    rw [he]
    exact ha.differentiableAt
  have hh := second_nonpos (fun t => (along hg i x t).differentiableAt) hd
    (fun t => by simpa only [Function.comp_apply,circle_zero] using hm _ (circle_norm i x t))
  rw [he,ha.deriv,circle_zero] at hh
  exact hh

theorem resolvent_upper (hs : 0 < s) (hh : 0 ≤ h) (hg : ContDiff ℝ ∞ g) (x : Velocity) :
    ∃ y, ‖y‖ = ‖x‖ ∧ g x ≤ resolvent s h g y := by
  let K := Metric.sphere (0 : Velocity) ‖x‖
  have hn (v : Velocity) : v ∈ K ↔ ‖v‖ = ‖x‖ := by simp [K]
  obtain ⟨y,hy,hm⟩ := (isCompact_sphere (0 : Velocity) ‖x‖).exists_isMaxOn
    ⟨x,(hn x).mpr rfl⟩ hg.continuous.continuousOn
  have he := (hn y).mp hy
  have hl := lap_at_max hg (x := y) (fun z hz => hm ((hn z).mpr (hz.trans he)))
  exact ⟨y,he,(hm ((hn x).mpr rfl)).trans (le_sub_iff_add_le.mpr <| add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hh (mul_nonpos_of_nonneg_of_nonpos (rate_nonneg hs _) hl)))⟩

theorem resolvent_lower (hs : 0 < s) (hh : 0 ≤ h) (hg : ContDiff ℝ ∞ g) (x : Velocity) :
    ∃ y, ‖y‖ = ‖x‖ ∧ resolvent s h g y ≤ g x := by
  obtain ⟨y,hy,hm⟩ := resolvent_upper hs hh ((contDiff_const (c := (0:ℝ))).sub hg) x
  rw [resolvent_sub contDiff_const hg] at hm
  have hz : resolvent s h (fun _ => 0) y = 0 := by simp [resolvent,Solid.lap_scalar]
  rw [hz,zero_sub,zero_sub,neg_le_neg_iff] at hm
  exact ⟨y,hy,hm⟩

end FengWangKac.KacFisherPropagation
