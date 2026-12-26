import FengWangKac.MomentGrowth
import FengWangKac.MomentGrowthBarrier

/-!
# Finite-interval Gaussian bound from mass and a density bound

For a scalar upper diffusion bound C, the widening Gaussian is a
supersolution after multiplying the density by a decreasing exponential
in time. A small quadratic penalty enforces the comparison at infinity.
This does not require any a priori estimate on higher moments.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

namespace MomentGrowth

open UpperBarrier

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {K L C ε : ℝ}

def decay (K C : ℝ) := 8 * π * K + 6 * C + 1

private theorem penalized (h : IsClassicalLandauSolution f σ)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (hε : 0 < ε)
    (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K)
    (hi : ∀ v, f 0 v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hc : ∀ t, 0 < t → ∀ v p, frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2) :
    ∀ t, 0 ≤ t → ∀ v, UpperBarrier.weighted (decay K C) f t v ≤ perturbed L C ε t v := by
  let k := decay K C
  have hk : 0 < k := by unfold k decay; positivity
  have he : Continuous (fun z : ℝ × Velocity => exp (-k * z.1)) := by fun_prop
  have hw : ContinuousOn (Function.uncurry (UpperBarrier.weighted k f)) (Ici 0 ×ˢ univ) :=
    he.continuousOn.mul h.continuous
  refine parabolic_comparison σ (hw.sub (perturbed_continuous hL hC ε))
    (fun t ht => contDiff_const.mul (h.space t ht))
    (fun t _ => perturbed_smooth L C ε t)
    (fun t ht v => (time h k ht v).differentiableAt)
    (fun t ht v => ((widening_time hL hC ht v).add_const (ε * (1 + ‖v‖ ^ 2))).differentiableAt)
    ?_ ?_ ?_
  · intro v
    rw [UpperBarrier.weighted,perturbed,widening_eq,mul_zero,exp_zero,one_mul,beta,mul_zero,add_zero]
    rw [show -L⁻¹ * ‖v‖ ^ 2 = -‖v‖ ^ 2 / L by ring]
    exact (hi v).trans (le_add_of_nonneg_right (by positivity))
  · intro T _ δ hδ
    refine ⟨√(K/ε),fun t ht v hv => (sub_nonpos.mpr ?_).trans hδ.le⟩
    have h₀ : exp (-k * t) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht.1)
    have h₁ : K ≤ ε * ‖v‖ ^ 2 := (div_le_iff₀' hε).mp (sqrt_le_iff.mp hv).2
    refine (mul_le_of_le_one_left (h.nonneg t ht.1 v) h₀).trans ((hb t ht.1 v).trans ?_)
    rw [perturbed,widening_eq]
    exact le_add_of_nonneg_of_le (by positivity) (h₁.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hε.le))
  · intro t ht v hv
    have htr : frameTrace (σ t v) ≤ 3 * C := by
      rw [frameTrace_eq_sum_basis]
      calc
        _ ≤ ∑ _ : Fin 3, C := Finset.sum_le_sum fun i _ => by
          simpa using hc t ht v (EuclideanSpace.single i 1)
        _ = _ := by simp
    have hr : 8 * π * f t v - k < -(6 * C) := by
      unfold k decay
      linarith only [mul_le_mul_of_nonneg_left (hb t ht.le v) (by positivity : 0 ≤ 8 * π)]
    have hv' : ε < UpperBarrier.weighted k f t v := by
      refine lt_of_le_of_lt ?_ hv
      rw [perturbed,widening_eq]
      exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right hε.le
        (le_add_of_nonneg_right (sq_nonneg _)))
    rw [residual h k ht v]
    refine lt_of_lt_of_le ?_ (perturbed_residual hL hC ht v _ (hc t ht v v) ε)
    refine (mul_lt_mul_of_pos_left hr (hε.trans hv')).trans ?_
    linarith only [mul_lt_mul_of_pos_right hv' hC,mul_le_mul_of_nonneg_left htr hε.le]

theorem widening_bound (h : IsClassicalLandauSolution f σ) (hK : 0 < K)
    (hL : 0 < L) (hC : 0 < C) (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K)
    (hi : ∀ v, f 0 v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hc : ∀ t, 0 < t → ∀ v p, frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2)
    (t : ℝ) (ht : 0 ≤ t) (v : Velocity) :
    f t v ≤ exp (decay K C * t) * (L * exp (-beta L C t * ‖v‖ ^ 2)) := by
  rw [← widening_eq,← inv_mul_le_iff₀ (exp_pos _),← exp_neg,← neg_mul]
  by_contra! hgap
  let d := UpperBarrier.weighted (decay K C) f t v - widening L C t v
  have hd : 0 < d := sub_pos.mpr hgap
  let ε := d / (2 * (1 + ‖v‖ ^ 2))
  have hε : 0 < ε := by unfold ε; positivity
  have he := penalized h hK hL hC hε hb hi hc t ht v
  rw [perturbed,show ε * (1 + ‖v‖ ^ 2) = d / 2 by unfold ε; field_simp] at he
  unfold d at he hd
  linarith only [he,hd]

end MomentGrowth

open MomentGrowth

/-- A local Gaussian upper envelope requires only the initial Gaussian
and uniform boundedness of a mass-normalized solution. -/
theorem IsClassicalLandauSolution.local_upper_of_mass
    {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {a : InitialBounds} {K : ℝ} (h : IsClassicalLandauSolution f σ)
    (hi : InitialDensity a (f 0)) (hK : 0 < K)
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K) :
    LocalGaussianUpper f := by
  let C := MomentCoefficient.upper K
  have hC : 0 < C := MomentCoefficient.upper_pos hK.le
  have hc (t : ℝ) (ht : 0 < t) (v p : Velocity) :
      frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2 := by
    rw [h.factor t ht]
    exact (MomentCoefficient.estimates hK.le (h.nonneg t ht.le)
      (hm t ht) (hb t ht.le) v p).1
  have hL := a.gaussian_pos
  intro T hT
  refine ⟨exp (decay K C * T) * a.L₀,by positivity,beta a.L₀ C T,beta_pos hL hC hT,?_⟩
  intro t ht v
  apply (widening_bound h hK hL hC hb hi.gaussian hc t ht.1 v).trans
  rw [mul_assoc]
  have hβ : beta a.L₀ C T ≤ beta a.L₀ C t :=
    inv_anti₀ (add_pos_of_pos_of_nonneg hL (mul_nonneg (by positivity) ht.1))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
    (by unfold decay; positivity))) ?_ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (sq_nonneg _))) hL.le

end FengWangKac
