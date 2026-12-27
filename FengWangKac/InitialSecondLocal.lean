import FengWangKac.InitialBernstein
import FengWangKac.InitialSecond
import FengWangKac.LandauUpperTrace

/-!
# Initial spatial bounds from local mass and density control

The first gradient estimate supplies continuity of the score. The
localized second derivative comparison then bounds the ordinary
spatial Hessian on every fixed velocity ball through positive time.
The bound may depend on the ball and on the local profile constants.
-/

noncomputable section
open Set Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac
open Higher Bernstein

/-- The operator norm of the ordinary Hessian is bounded by the
Euclidean norm of its nine coordinate entries. -/
theorem gradient_derivative_le_hessianSquare {f : Velocity → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : Velocity) : ‖fderiv ℝ (gradient f) v‖ ≤ √(hessianSquare f v) := by
  let A := fderiv ℝ (gradient f) v
  have he (p q : Velocity) : ⟪A p,q⟫_ℝ = D p (D q f) v := by
    have hd := (smooth_gradient hf).differentiable (by simp) v
    simpa only [gradient_inner] using (D_inner_const hd p q).symm
  have hs : hessianSquare f v = ∑ i, ‖A (basis i)‖^2 := by
    unfold hessianSquare
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← basis_squares]
    simp only [secondPartial,he]
  rw [hs]
  refine A.opNorm_le_bound (sqrt_nonneg _) fun x => ?_
  have hx : (∑ i, ⟪x,basis i⟫_ℝ • basis i) = x := by
    simpa only [basis, EuclideanSpace.basisFun_apply, real_inner_comm _ x] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' x
  have ha := congrArg A hx
  simp only [map_sum,map_smul] at ha
  rw [← ha]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |⟪x,basis i⟫_ℝ|) (fun i => ‖A (basis i)‖)
  simp only [sq_abs,basis_squares] at h
  rw [← Real.sqrt_sq (show 0 ≤ ∑ i, |⟪x,basis i⟫_ℝ| * ‖A (basis i)‖ from
    Finset.sum_nonneg fun _ _ => by positivity)]
  refine (sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]

/-- A preliminary bound, uniform on each fixed ball for positive times
up to one, obtained without any initial continuity of the Hessian. -/
theorem IsClassicalLandauSolution.rough_initial_bounds {u : ℝ → Velocity → ℝ}
    {σ : ℝ → Velocity → DiffusionFrame} {a : InitialBounds}
    (h : IsClassicalLandauSolution u σ) (hi : InitialControl a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    ∃ l > (0:ℝ), ∃ L > (0:ℝ), ∃ G > (0:ℝ),
      (∀ t, 0 ≤ t → t ≤ 1 → GaussianProfile l L (u t)) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) ∧
      (∀ R : ℝ, ∃ K > (0:ℝ), ∀ t, 0 < t → t ≤ 1 → ∀ v, ‖v‖ ≤ R →
        ‖fderiv ℝ (gradient (u t)) v‖ ≤ K) := by
  have hu := h.local_upper_of_control hi hb
  have hp := LandauUpperTrace.positive_of_control h hi hs hb
  obtain ⟨l,hl,L,hL,hg⟩ := h.profiles_of_upper_control hi
    (h.mass_of_upper_control hi hs hu) hu 1 zero_le_one
  obtain ⟨G,hG,hb'⟩ := LocalBernstein.uniform_gradient_control a hl hL
  have hgrad := hb' 1 u σ hi h hs (h.score_continuous_of_local_norms hi hs hb) hp hg
  refine ⟨l,hl,L,hL,G,hG,hg,hgrad,?_⟩
  intro R
  obtain ⟨K,hK,hr⟩ := local_hessian_ratio_bound h hi hs (fun t ht => hp t ht.le)
    hl hL hG.le hg hgrad R
  refine ⟨√K * L,by positivity,?_⟩
  intro t ht ht' v hv
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  have h₁ := (hg t ht.le ht').pointwise_bounds hf.continuous v
  have h₂ : u t v ≤ L := h₁.2.trans (mul_le_of_le_one_right hL.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (sq_nonneg _))))
  have h₃ : hessianSquare (u t) v ≤ K * u t v ^ 2 :=
    (div_le_iff₀ (pow_pos (hp t ht.le v) 2)).mp (hr t ht ht' v hv)
  refine (gradient_derivative_le_hessianSquare hf v).trans ((sqrt_le_sqrt h₃).trans ?_)
  rw [Real.sqrt_mul hK.le, Real.sqrt_sq (hp t ht.le v).le]
  exact mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg _)

end FengWangKac
