import FengWangKac.InitialBernsteinLocalized
import FengWangKac.InitialComparison
import FengWangKac.InitialBarrierAffine

/-!
# Initial continuity estimate for the absolute gradient

The affine barrier controls the residual everywhere, including far
from its center. The quartic comparison then gives an estimate of
order time for the weighted squared gradient difference, with the
same constants at every center.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.InitialBernstein
open Bernstein Higher Moment

variable {K C c : ℝ}

private theorem barrier_bound (a : InitialBounds) (hK : 0 < K) (hC : 0 < C) :
    ∃ J ≥ (1:ℝ), ∃ L : ℝ, 14*C+1 ≤ L ∧
      8 * π * K^2 < J*(L-6*C) ∧ curvatureBound a ≤ J ∧
        K + a.L₀ ≤ J ∧ slopeBound a ≤ J := by
  let J := 1 + curvatureBound a + K + a.L₀ + slopeBound a
  have hs := slopeBound_pos a
  have hh := curvatureBound_pos a
  have hg := a.gaussian_pos
  have hJ : 1 ≤ J := by unfold J; linarith
  refine ⟨J,hJ,14*C+1+8*π*K^2,le_add_of_nonneg_right (by positivity),?_,?_,?_,?_⟩
  · have h : 8*π*K^2 < 14*C+1+8*π*K^2-6*C := by linarith
    exact h.trans_le (le_mul_of_one_le_left (le_trans (by positivity) h.le) hJ)
  all_goals unfold J; linarith

private theorem weighted_range {χ : Velocity → ℝ} {x : Velocity} (hx : χ x ∈ Icc (0:ℝ) 1)
    (f : Velocity → ℝ) :
    weightedCutoff 3 χ x * gradientSquare f x ∈ Icc (0 : ℝ) (effectiveGradient f x) := by
  have hv := bracket_pos x
  have hg : 0 ≤ gradientSquare f x := sq_nonneg _
  have hh := hx.1
  rw [weightedCutoff,div_mul_eq_mul_div,effectiveGradient]
  exact ⟨by positivity, (div_le_div_of_nonneg_right (mul_le_of_le_one_left hg hx.2)
    (by positivity)).trans (div_le_div_of_nonneg_left hg (by positivity)
      (pow_le_pow_right₀ (bracket_ge_one x) (by decide)))⟩

theorem gradient_difference_bound (a : InitialBounds) (hK : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ A > (0 : ℝ), ∀ u σ, InitialControl a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ∀ T : ℝ, 0 < T → T ≤ 1 → (∀ t ∈ Icc 0 T, ∀ v, u t v ≤ K) →
      (∀ t ∈ Ioc 0 T, Coefficients (u t) C c) →
      ∀ x, ‖gradient (u T) x - gradient (u 0) x‖^2 ≤ A*T*bracket x^6 := by
  obtain ⟨D,hD,hcut⟩ := gradient_cutoff hC
  obtain ⟨J,hJ,L,hL,he,hb,hb',hb''⟩ := barrier_bound a hK hC
  obtain ⟨A,hA,hbound⟩ := initial_gradient_comparison hc (mainError C c (2*K)+D)
    (source a K) (16*π*K^2) (zero_le_one.trans hJ) hC.le hL
  refine ⟨A,hA,?_⟩
  intro u σ hi h hs T hT ht' hu ha x
  obtain ⟨χ,hχ,hcompact,hr,hx,hcost⟩ := hcut x
  let φ := weightedCutoff 3 χ
  let V := residual u x
  let Z := fun t v => φ v * gradientSquare (V t) v
  let W := fun t => effectiveGradient (V t)
  have hφ : ContDiff ℝ ∞ φ := weightedCutoff_smooth 3 hχ
  have hv : ContDiffOn ℝ ∞ (Function.uncurry V) (Ioi 0 ×ˢ univ) := residual_smooth hs x
  have hz : ContinuousOn (Function.uncurry Z) (Ioi 0 ×ˢ univ) :=
    (hφ.continuous.comp continuous_snd).continuousOn.mul
      ((smooth_joint_gradient hv).continuousOn.norm.pow 2)
  have hσ (t) (ht : t ∈ Ioc 0 T) (v p : Velocity) :
      frameQuadratic (σ t v) p ≤ C * ‖p‖^2 := by
    rw [h.factor t ht.1]
    exact (ha t ht).upper v p
  have h₂ : (1+1 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
  have hspace (t) (ht : 0 < t) : ContDiff ℝ (1+1) (V t) :=
    (smooth_space hv ht).of_le h₂
  have htime (t) (ht : 0 < t) (v : Velocity) : DifferentiableAt ℝ (fun s => V s v) t :=
    (h.time t ht v).sub_const _
  have hl : ∀ t ∈ Icc 0 T, ∀ v, |V t v| ≤ J*(‖v-x‖^2+L*t) := by
    refine InitialBarrier.affine x hC.le hJ hL he hσ (residual_continuous h x)
      hspace htime ?_ ?_ ?_
    · intro t ht v
      exact residual_operator h hs ht.1 x v (hu t ⟨ht.1.le,ht.2⟩ v)
    · intro v
      exact (residual_initial hi x v).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    · intro t ht v
      rw [mul_add,mul_one]
      exact (residual_linear hi h ht.1 (hu t ht) x v).trans
        (add_le_add hb' (mul_le_mul_of_nonneg_right hb'' (norm_nonneg _)))
  obtain ⟨R,hR⟩ := hcompact.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hh : Z T x ≤ A*T := by
    refine hbound hT ht' x σ Z V W hz hv.continuousOn ?_ ?_ ⟨R,?_⟩
      (fun t _ v => weighted_range (hr v) (V t)) ?_ ?_ hl hσ
    · intro t ht
      have hf : ContDiff ℝ ∞ (V t) := smooth_space hv ht
      exact ⟨(hφ.mul ((smooth_gradient hf).norm_sq ℝ)).of_le h₂,hspace t ht⟩
    · intro t ht v
      have hd : DifferentiableAt ℝ (fun s => gradientSquare (V s) v) t :=
        (time_gradient_diff hv ht v).hasDerivAt.norm_sq.differentiableAt
      exact ⟨hd.const_mul _,htime t ht v⟩
    · intro t _ v hvr
      have heq : χ v = 0 := by
        by_contra hn
        have hm := hR (subset_tsupport χ (show v ∈ Function.support χ from hn))
        rw [Metric.mem_closedBall,dist_zero_right] at hm
        exact hvr.not_ge hm
      simp only [Z,φ,weightedCutoff,heq,zero_div,zero_mul]
    · intro t ht v hpos
      have hv' : 0 < χ v := lt_of_le_of_ne (hr v).1 fun hzero => by
        simp only [Z,φ,weightedCutoff,← hzero,zero_div,zero_mul,lt_self_iff_false] at hpos
      exact localized_evolution hi h hs hc hK hD ht.1 (ha t ht) x v
        (hu t ⟨ht.1.le,ht.2⟩ v) hχ hv' (hr v).2
        (hcost v _ (weightedCutoff_pos 3 hv') (hσ t ht v))
    · intro t ht v
      exact residual_square_evolution h hs ht.1 (ha t ht) x v (hu t ⟨ht.1.le,ht.2⟩ v)
  have hx' := bracket_pos x
  unfold Z φ V gradientSquare weightedCutoff at hh
  rw [hx,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),
    residual_gradient ((h.space T hT).differentiable (by simp))] at hh
  exact hh

end FengWangKac.InitialBernstein
