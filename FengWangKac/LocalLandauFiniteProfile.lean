import FengWangKac.LocalLandauFiniteBarrier

/-!
# A local Gaussian upper estimate from mass and local boundedness

On a fixed finite horizon the density ceiling bounds both the
reaction and the diffusion coefficient. The widening Gaussian gives
a majorant common to the whole interval.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

namespace MomentGrowth

open UpperBarrier

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {S K L C ε : ℝ}

private theorem penalized_until (h : IsClassicalLandauSolution f σ)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (hε : 0 < ε)
    (hb : ∀ t, 0 ≤ t → t ≤ S → ∀ v, f t v ≤ K)
    (hi : ∀ v, f 0 v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hc : ∀ t, 0 < t → t ≤ S → ∀ v p, frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2) :
    ∀ t, 0 ≤ t → t ≤ S → ∀ v, UpperBarrier.weighted (decay K C) f t v ≤ perturbed L C ε t v := by
  let k := decay K C
  have hk : 0 < k := by unfold k decay; positivity
  have he : Continuous (fun z : ℝ × Velocity => exp (-k * z.1)) := by fun_prop
  have hw : ContinuousOn (Function.uncurry (UpperBarrier.weighted k f)) (Ici 0 ×ˢ univ) :=
    he.continuousOn.mul h.continuous
  refine parabolic_comparison_until σ (hw.sub (perturbed_continuous hL hC ε))
    (fun t ht => contDiff_const.mul (h.space t ht))
    (fun t _ => perturbed_smooth L C ε t)
    (fun t ht v => (time h k ht v).differentiableAt)
    (fun t ht v => ((widening_time hL hC ht v).add_const (ε * (1 + ‖v‖ ^ 2))).differentiableAt)
    ?_ ?_ ?_
  · intro v
    rw [UpperBarrier.weighted,perturbed,widening_eq,mul_zero,exp_zero,one_mul,beta,mul_zero,add_zero]
    rw [show -L⁻¹ * ‖v‖ ^ 2 = -‖v‖ ^ 2 / L by ring]
    exact (hi v).trans (le_add_of_nonneg_right (by positivity))
  · intro T _ hTS δ hδ
    refine ⟨√(K/ε),fun t ht v hv => (sub_nonpos.mpr ?_).trans hδ.le⟩
    have h₀ : exp (-k * t) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht.1)
    have h₁ : K ≤ ε * ‖v‖ ^ 2 := (div_le_iff₀' hε).mp (sqrt_le_iff.mp hv).2
    refine (mul_le_of_le_one_left (h.nonneg t ht.1 v) h₀).trans ((hb t ht.1 (ht.2.trans hTS) v).trans ?_)
    rw [perturbed,widening_eq]
    exact le_add_of_nonneg_of_le (by positivity) (h₁.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hε.le))
  · intro t ht hts v hv
    have htr : frameTrace (σ t v) ≤ 3 * C := by
      rw [frameTrace_eq_sum_basis]
      calc
        _ ≤ ∑ _ : Fin 3, C := Finset.sum_le_sum fun i _ => by
          simpa using hc t ht hts v (EuclideanSpace.single i 1)
        _ = _ := by simp
    have hr : 8 * π * f t v - k < -(6 * C) := by
      unfold k decay
      linarith only [mul_le_mul_of_nonneg_left (hb t ht.le hts v) (by positivity : 0 ≤ 8 * π)]
    have hv' : ε < UpperBarrier.weighted k f t v := by
      refine lt_of_le_of_lt ?_ hv
      rw [perturbed,widening_eq]
      exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right hε.le
        (le_add_of_nonneg_right (sq_nonneg _)))
    rw [residual h k ht v]
    refine lt_of_lt_of_le ?_ (perturbed_residual hL hC ht v _ (hc t ht hts v v) ε)
    refine (mul_lt_mul_of_pos_left hr (hε.trans hv')).trans ?_
    linarith only [mul_lt_mul_of_pos_right hv' hC,mul_le_mul_of_nonneg_left htr hε.le]

theorem widening_bound_until (h : IsClassicalLandauSolution f σ) (hK : 0 < K)
    (hL : 0 < L) (hC : 0 < C) (hb : ∀ t, 0 ≤ t → t ≤ S → ∀ v, f t v ≤ K)
    (hi : ∀ v, f 0 v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hc : ∀ t, 0 < t → t ≤ S → ∀ v p, frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2)
    (t : ℝ) (ht : 0 ≤ t) (hts : t ≤ S) (v : Velocity) :
    f t v ≤ exp (decay K C * t) * (L * exp (-beta L C t * ‖v‖ ^ 2)) := by
  rw [← widening_eq,← inv_mul_le_iff₀ (exp_pos _),← exp_neg,← neg_mul]
  by_contra! hgap
  let d := UpperBarrier.weighted (decay K C) f t v - widening L C t v
  have hd : 0 < d := sub_pos.mpr hgap
  let ε := d / (2 * (1 + ‖v‖ ^ 2))
  have hε : 0 < ε := by unfold ε; positivity
  have he := penalized_until h hK hL hC hε hb hi hc t ht hts v
  rw [perturbed,show ε * (1 + ‖v‖ ^ 2) = d / 2 by unfold ε; field_simp] at he
  unfold d at he hd
  linarith only [he,hd]

end MomentGrowth

open MomentGrowth

theorem IsClassicalLandauSolution.local_upper_of_local_bound
    {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {a : InitialBounds} (h : IsClassicalLandauSolution f σ)
    (hi : InitialDensity a (f 0))
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hb : ∀ S : ℝ, 0 < S → ∃ K, ∀ t, 0 ≤ t → t ≤ S → ∀ v, f t v ≤ K) :
    LocalGaussianUpper f := by
  intro T hT
  obtain ⟨K,hbK⟩ := hb (T+1) (by linarith)
  have hb' (t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) := hbK t ht (htT.trans (le_add_of_nonneg_right zero_le_one))
  have hK := (hi.pos 0).trans_le (hb' 0 le_rfl hT 0)
  let C := MomentCoefficient.upper K
  have hC : 0 < C := MomentCoefficient.upper_pos hK.le
  have hc (t : ℝ) (ht : 0 < t) (htT : t ≤ T) (v p : Velocity) :
      frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2 := by
    rw [h.factor t ht]
    exact (MomentCoefficient.estimates hK.le (h.nonneg t ht.le)
      (hm t ht) (hb' t ht.le htT) v p).1
  have hL := a.gaussian_pos
  refine ⟨exp (decay K C * T) * a.L₀,by positivity,beta a.L₀ C T,beta_pos hL hC hT,?_⟩
  intro t ht v
  apply (widening_bound_until h hK hL hC hb' hi.gaussian hc t ht.1 ht.2 v).trans
  rw [mul_assoc]
  have hβ : beta a.L₀ C T ≤ beta a.L₀ C t :=
    inv_anti₀ (add_pos_of_pos_of_nonneg hL (mul_nonneg (by positivity) ht.1))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
    (by unfold decay; positivity))) ?_ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (sq_nonneg _))) hL.le

/-- On a finite interval the upper envelope and mass normalization
also give a strict Gaussian lower envelope. -/
theorem IsClassicalLandauSolution.profiles_of_upper_control
    {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {a : InitialBounds} (h : IsClassicalLandauSolution f σ)
    (hi : InitialControl a (f 0))
    (hm : ∀ t, 0 ≤ t → (∫ v, f t v) = 1) (hu : LocalGaussianUpper f)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ l > (0:ℝ), ∃ L > (0:ℝ), ∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (f t) := by
  obtain ⟨K,hK,α,hα,hg⟩ := hu T hT
  let C := MomentCoefficient.upper K
  have hC : 0 < C := MomentCoefficient.upper_pos hK.le
  have hb (t) (ht : 0 ≤ t) (htT : t ≤ T) (v) : f t v ≤ K :=
    (hg t ⟨ht,htT⟩ v).trans (mul_le_of_le_one_right hK.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg _))))
  have hc (t) (ht : 0 < t) (htT : t ≤ T) (v p : Velocity) :
      landauQuadratic (f t) v p ≤ C * ‖p‖ ^ 2 :=
    (MomentCoefficient.estimates hK.le (h.nonneg t ht.le) (hm t ht.le) (hb t ht.le htT) v p).1
  let d := exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁)
  let b := 2 * a.L₁
  let κ := 2 * b * (3 * C) + 1
  have hd : 0 < d := exp_pos _
  have hκ : 0 ≤ κ := by
    have := a.gradient_pos
    unfold κ b
    positivity
  let l := min α (d * exp (-(κ*T)))
  let L := max K b
  have hL : K ≤ L := le_max_left _ _
  have hLb : b ≤ L := le_max_right _ _
  have hl : 0 < l := lt_min hα (by positivity)
  refine ⟨l,hl,L,hK.trans_le hL,?_⟩
  intro t ht htT
  have hh (v) : gaussianBarrier d b κ t v ≤ f t v := h.finite_lower_control hi hC hc t ht htT v
  have hp (v) := (gaussianBarrier_pos hd b κ t v).trans_le (hh v)
  refine ⟨⟨hp,hm t ht⟩,ae_of_all _ (fun v => ?_),ae_of_all _ (fun v => ?_)⟩
  · refine le_trans ?_ (hh v)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le).trans ?_
    rw [gaussianBarrier, mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd.le
    linarith only [mul_le_mul_of_nonneg_right hLb (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_left htT hκ]
  · exact (hg t ⟨ht,htT⟩ v).trans (mul_le_mul hL
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)))
      (exp_pos _).le (hK.trans_le hL).le)

theorem IsClassicalLandauSolution.profiles_of_local_upper
    {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {a : InitialBounds} (h : IsClassicalLandauSolution f σ)
    (hi : InitialDensity a (f 0))
    (hm : ∀ t, 0 ≤ t → (∫ v, f t v) = 1) (hu : LocalGaussianUpper f)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ l > (0:ℝ), ∃ L > (0:ℝ), ∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (f t) :=
  IsClassicalLandauSolution.profiles_of_upper_control h hi.control hm hu T hT

end FengWangKac
