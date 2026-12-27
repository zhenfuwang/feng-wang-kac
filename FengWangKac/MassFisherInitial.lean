import FengWangKac.InitialBernsteinLocalized
import FengWangKac.MassFisherQuartic
import FengWangKac.MassFisherShell

/-!
# Local initial estimate for the spatial gradient

An upper bound on the larger cylinder follows from joint continuity
on compact sets. The difference estimate inside the half-radius ball
does not use any bound on the density outside the cylinder.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.MassFisher
open Bernstein Higher Moment InitialBernstein FiniteCeiling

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
    ∃ A > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ∀ R T : ℝ, 4 ≤ R → 0 < T → T ≤ 1 →
      (∀ t ∈ Icc 0 T, ∀ v, ‖v‖ ≤ R → u t v ≤ K) →
      (∀ t ∈ Ioc 0 T, Coefficients (u t) C c) →
      ∀ x, ‖x‖ ≤ R/2 → ‖gradient (u T) x - gradient (u 0) x‖^2 ≤ A*T*bracket x^6 := by
  obtain ⟨D,hD,hcut⟩ := shell_cost hC
  have hd : 0 < D * 2^2 := by positivity
  obtain ⟨J,hJ,L,hL,he,hb,hb',hb''⟩ := barrier_bound a hK hC
  obtain ⟨A,hA,hbound⟩ := quartic_comparison hc (mainError C c (2*K)+D * 2^2)
    (source a K) (16*π*K^2) (zero_le_one.trans hJ) hC.le hL
  refine ⟨A,hA,?_⟩
  intro u σ hi h hs R T hR hT ht' hu ha x hxR
  have hR' : 0 < R := by linarith
  let χ := shell R 2
  have hχ : ContDiff ℝ ∞ χ := shell_smooth _ _
  have hr := shell_range R 2
  have hcost := hcut R 2 (by linarith) (by norm_num)
  have hx : χ x = 1 := by
    have h₁ := shell_one (d := 1/2) (v := x) hR' (by norm_num) (by linarith)
    norm_num at h₁
    exact h₁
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
  have hl : ∀ t ∈ Icc 0 T, ∀ v, ‖v‖ ≤ R → |V t v| ≤ J*(‖v-x‖^2+L*t) := by
    refine affine x (by linarith) hC.le hJ hL he hσ (residual_continuous h x)
      hspace htime ?_ ?_ ?_
    · intro t ht v hvR
      exact residual_operator h hs ht.1 x v (hu t ⟨ht.1.le,ht.2⟩ v hvR)
    · intro v
      exact (residual_initial hi.control x v).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    · intro t ht v hvR
      rw [mul_add,mul_one]
      refine le_trans ?_ (add_le_add hb' (mul_le_mul_of_nonneg_right hb'' (norm_nonneg (v-x))))
      rw [show V t v = residual u x t v from rfl,InitialBernstein.residual,← sub_sub]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (slope_bound hi.control x) (norm_nonneg _))))
      rw [abs_of_nonneg (h.nonneg t ht.1 v), ← Real.norm_eq_abs]
      exact add_le_add (hu t ht v hvR) (hi.bounded x)
  have hh : Z T x ≤ A*T := by
    refine hbound hT ht' R x (by linarith) σ Z V W hz hv.continuousOn ?_ ?_ ?_
      (fun t _ v => weighted_range (hr v) (V t)) ?_ ?_ hl hσ
    · intro t ht
      have hf : ContDiff ℝ ∞ (V t) := smooth_space hv ht
      exact ⟨(hφ.mul ((smooth_gradient hf).norm_sq ℝ)).of_le h₂,hspace t ht⟩
    · intro t ht v
      have hd : DifferentiableAt ℝ (fun s => gradientSquare (V s) v) t :=
        (time_gradient_diff hv ht v).hasDerivAt.norm_sq.differentiableAt
      exact ⟨hd.const_mul _,htime t ht v⟩
    · intro t _ v hvr
      have heq : χ v = 0 := shell_zero hR' (by norm_num : (0:ℝ)<2) hvr.ge
      simp only [Z,φ,weightedCutoff,heq,zero_div,zero_mul]
    · intro t ht v hvR hpos
      have hv' : 0 < χ v := lt_of_le_of_ne (hr v).1 fun hzero => by
        simp only [Z,φ,weightedCutoff,← hzero,zero_div,zero_mul,lt_self_iff_false] at hpos
      exact InitialBernstein.localized_evolution hi.control h hs hc hK hd ht.1 (ha t ht) x v
        (hu t ⟨ht.1.le,ht.2⟩ v hvR) hχ hv' (hr v).2
        (hcost v _ (weightedCutoff_pos 3 hv') (hσ t ht v))
    · intro t ht v hvR
      exact residual_square_evolution h hs ht.1 (ha t ht) x v (hu t ⟨ht.1.le,ht.2⟩ v hvR)
  have hx' := bracket_pos x
  unfold Z φ V gradientSquare weightedCutoff at hh
  rw [hx,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),
    residual_gradient ((h.space T hT).differentiable (by simp))] at hh
  exact hh

end FengWangKac.MassFisher
