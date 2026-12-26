import FengWangKac.Kernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A parabolic comparison principle on velocity space

Section 2.1 of Feng and Wang, arXiv:2612.05077v1. We use the columns of
a diffusion square root to compute the contraction with a spatial Hessian.
These directions are held fixed when differentiating at the chosen point.
They need no regularity and may span a proper subspace.
-/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac

/-- Columns of a square root of the diffusion matrix. -/
abbrev DiffusionFrame := Fin 3 → Velocity

/-- The quadratic form of the matrix `σ σᵀ`. -/
def frameQuadratic (σ : DiffusionFrame) (v : Velocity) := ∑ k, ⟪v, σ k⟫_ℝ ^ 2

/-- The trace of the matrix `σ σᵀ`. -/
def frameTrace (σ : DiffusionFrame) := ∑ k, ‖σ k‖ ^ 2

/-- Second derivative in a fixed direction. -/
def directionalSecond (u : Velocity → ℝ) (v w : Velocity) :=
  deriv (deriv (fun r : ℝ => u (v + r • w))) 0

/-- The nondivergence operator `(σ σᵀ) : D²u` at `v`. -/
def frameLaplacian (σ : DiffusionFrame) (u : Velocity → ℝ) (v : Velocity) :=
  ∑ k, directionalSecond u v (σ k)

private theorem second_nonpos_at_max {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : DifferentiableAt ℝ (deriv g) 0)
    (hmax : ∀ r, g r ≤ g 0) : deriv (deriv g) 0 ≤ 0 := by
  have hm : IsLocalMax g 0 := Eventually.of_forall hmax
  by_contra! hpos
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg'.hasDerivAt).2
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hs (Ioi_mem_nhds hpos))
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope g (show 0 < b from hb)
    hg.continuous.continuousOn hg.differentiableOn
  have h : 0 < slope (deriv g) 0 c := hb' hc
  rw [slope_def_field, hm.deriv_eq_zero, sub_zero, sub_zero] at h
  have hc' : 0 < deriv g c := by
    by_contra! hn
    exact not_le.mpr h (div_nonpos_of_nonpos_of_nonneg hn hc.1.le)
  exact (not_le.mpr hc') (he.trans_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax b)) (sub_nonneg.mpr (le_of_lt hb))))

private theorem time_nonneg_at_max {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg : DifferentiableAt ℝ g t) (hmax : ∀ s ∈ Icc 0 t, g s ≤ g t) :
    0 ≤ deriv g t := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hg.hasDerivAt).1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs hs'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax s ⟨le_of_lt hs', le_of_lt hs⟩))
    (sub_nonpos.mpr (le_of_lt hs))

private theorem frameLaplacian_le_at_max {u f : Velocity → ℝ} {v : Velocity}
    (hu : ContDiff ℝ (1 + 1) u) (hf : ContDiff ℝ (1 + 1) f)
    (hm : ∀ w, u w - f w ≤ u v - f v) (σ : DiffusionFrame) :
    frameLaplacian σ u v ≤ frameLaplacian σ f v := by
  refine Finset.sum_le_sum fun k _ => ?_
  let γ (r : ℝ) := v + r • σ k
  have hc : ContDiff ℝ (1 + 1) γ := by unfold γ; fun_prop
  have du := (hu.comp hc).differentiable (by simp)
  have df := (hf.comp hc).differentiable (by simp)
  have du' := (hu.comp hc).deriv'.differentiable le_rfl
  have df' := (hf.comp hc).deriv'.differentiable le_rfl
  have hsub : deriv ((u ∘ γ) - (f ∘ γ)) = deriv (u ∘ γ) - deriv (f ∘ γ) :=
    funext fun x => deriv_sub (du x) (df x)
  have hmax : ∀ r : ℝ, ((u ∘ γ) - (f ∘ γ)) r ≤ ((u ∘ γ) - (f ∘ γ)) 0 := by
    intro r
    simpa [γ] using hm (γ r)
  have h := second_nonpos_at_max (du.sub df)
    (by rw [hsub]; exact (du' 0).sub (df' 0)) hmax
  rw [hsub, deriv_sub (du' 0) (df' 0)] at h
  exact sub_nonpos.mp h

/-- Strict comparison on the full half-space. Only points where `u > f`
need a strict PDE inequality, so the same result covers exterior barriers
already controlled on a ball. The upper bound at spatial infinity is uniform
on each finite time cylinder. -/
theorem parabolic_comparison {u f : ℝ → Velocity → ℝ}
    (σ : ℝ → Velocity → DiffusionFrame)
    (hc : ContinuousOn (fun p : ℝ × Velocity => u p.1 p.2 - f p.1 p.2) (Ici 0 ×ˢ univ))
    (hu : ∀ t : ℝ, 0 < t → ContDiff ℝ (1 + 1) (u t))
    (hf : ∀ t : ℝ, 0 < t → ContDiff ℝ (1 + 1) (f t))
    (htu : ∀ t : ℝ, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => u s v) t)
    (htf : ∀ t : ℝ, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => f s v) t)
    (hinit : ∀ v, u 0 v ≤ f 0 v)
    (htail : ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ v, R ≤ ‖v‖ → u t v - f t v ≤ ε)
    (hpde : ∀ t : ℝ, 0 < t → ∀ v, f t v < u t v →
      deriv (fun s => u s v) t - frameLaplacian (σ t v) (u t) v <
      deriv (fun s => f s v) t - frameLaplacian (σ t v) (f t) v) :
    ∀ T : ℝ, 0 ≤ T → ∀ v, u T v ≤ f T v := by
  intro T hT v
  by_contra! hv
  obtain ⟨R, hR⟩ := htail T hT _ (sub_pos.mpr hv)
  let B := Metric.closedBall (0 : Velocity) (max R ‖v‖)
  have hvB : v ∈ B := by
    unfold B
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right _ _
  have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Velocity) (max R ‖v‖))
  have htv : (T, v) ∈ Icc 0 T ×ˢ B := ⟨⟨hT, le_rfl⟩, hvB⟩
  obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, hm⟩ := hcompact.exists_isMaxOn ⟨_, htv⟩
    (hc.mono fun p hp => ⟨hp.1.1, mem_univ _⟩)
  have hgap : u T v - f T v ≤ u t x - f t x := hm htv
  have hpos := (sub_pos.mpr hv).trans_le hgap
  have ht₀ : 0 < t := by
    rcases ht.1.eq_or_lt with hz | hp
    · change 0 = t at hz
      subst t
      exact (not_le.mpr hpos (sub_nonpos.mpr (hinit x))).elim
    · exact hp
  have hmx (w : Velocity) : u t w - f t w ≤ u t x - f t x := by
    by_cases hw : w ∈ B
    · exact hm (show (t, w) ∈ Icc 0 T ×ˢ B from ⟨ht, hw⟩)
    · unfold B at hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact (hR t ht w ((le_max_left _ _).trans (le_of_not_ge hw))).trans hgap
  have hmt : 0 ≤ deriv (fun s => u s x - f s x) t := by
    refine time_nonneg_at_max ht₀ ((htu t ht₀ x).sub (htf t ht₀ x)) ?_
    intro s hs
    exact hm (show (s, x) ∈ Icc 0 T ×ˢ B from ⟨⟨hs.1, hs.2.trans ht.2⟩, hx⟩)
  rw [deriv_fun_sub (htu t ht₀ x) (htf t ht₀ x)] at hmt
  have hspace := frameLaplacian_le_at_max (hu t ht₀) (hf t ht₀) hmx (σ t x)
  linarith only [hspace, hmt, hpde t ht₀ x (sub_pos.mp hpos)]

end FengWangKac
