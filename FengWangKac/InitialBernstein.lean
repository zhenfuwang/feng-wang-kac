import FengWangKac.InitialBernsteinBound
import FengWangKac.LandauLocalNorms
import FengWangKac.MomentCoefficient
import FengWangKac.MomentGrowthGaussian

/-!
# Gradient and score traces from local mass and density bounds

An upper Gaussian on a finite interval gives the moment and the
coefficient estimates needed by the affine argument. The weighted
initial gradient error vanishes locally uniformly as time tends to
zero. No initial trace of the Hessian is assumed.
-/

noncomputable section
open Real Set MeasureTheory Filter
open scoped ContDiff Topology

namespace FengWangKac.IsClassicalLandauSolution
open InitialBernstein MomentGrowth

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem coefficients_of_local_norms (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0)) (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) (T : ℝ) (hT : 0 ≤ T) :
    ∃ K > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
      (∀ t ∈ Icc 0 T, ∀ v, u t v ≤ K) ∧ ∀ t ∈ Ioc 0 T, Moment.Coefficients (u t) C c := by
  have hu := h.local_upper_of_local_norms hi hb
  have hm := h.mass_of_local_upper hi hs hu
  obtain ⟨K,hK,α,hα,hg⟩ := hu T hT
  let M := ∫ v : Velocity, bracket v ^ 2 * (K * exp (-α * ‖v‖ ^ 2))
  obtain ⟨C,hC,c,hc,hco⟩ := moment_coefficients_of_order K M (by decide : 2 ≠ 0)
  have hk (t : ℝ) (ht : t ∈ Icc 0 T) (v : Velocity) : u t v ≤ K :=
    (hg t ht v).trans (mul_le_of_le_one_right hK.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg _))))
  refine ⟨K,hK,C,hC,c,hc,hk,?_⟩
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  have hj := integrable_of_upper 2 (h.space t ht.1).continuous (h.nonneg t ht.1.le)
    hα (hg t ht')
  refine hco _ (h.nonneg t ht.1.le) (hm t ht.1.le) (hk t ht') hj ?_
  exact integral_mono hj (gaussian_power 2 K hα)
    (fun v => mul_le_mul_of_nonneg_left (hg t ht' v) (sq_nonneg _))

theorem initial_gradient_estimate (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0)) (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    ∃ A > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ v,
      ‖gradient (u t) v - gradient (u 0) v‖ ^ 2 ≤ A * t * bracket v ^ 6 := by
  obtain ⟨K,hK,C,hC,c,hc,hk,ha⟩ := h.coefficients_of_local_norms hi hs hb 1 zero_le_one
  obtain ⟨A,hA,he⟩ := gradient_difference_bound a hK hC hc
  refine ⟨A,hA,?_⟩
  intro t ht v
  rcases ht.1.eq_or_lt with rfl | hpos
  · simp
  exact he u σ hi h hs t hpos ht.2 (fun s hs => hk s ⟨hs.1,hs.2.trans ht.2⟩)
    (fun s hs => ha s ⟨hs.1,hs.2.trans ht.2⟩) v

theorem gradient_continuous_of_local_norms (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0)) (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  obtain ⟨A,_,ha⟩ := h.initial_gradient_estimate hi hs hb
  let S := Ici (0:ℝ) ×ˢ (univ : Set Velocity)
  intro z hz
  have ht : 0 ≤ z.1 := hz.1
  rcases ht.eq_or_lt with ht | ht
  case inr =>
    exact ((Bernstein.smooth_joint_gradient hs).continuousOn.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show z ∈ Ioi 0 ×ˢ univ from
        ⟨ht,mem_univ _⟩))).continuousWithinAt
  have hbr : Continuous bracket := by unfold bracket; fun_prop
  have hc : Continuous (fun y : ℝ × Velocity => √(A * y.1 * bracket y.2 ^ 6)) :=
    ((continuous_const.mul continuous_fst).mul ((hbr.comp continuous_snd).pow 6)).sqrt
  have htend : Tendsto (fun y : ℝ × Velocity => √(A * y.1 * bracket y.2 ^ 6))
      (𝓝[S] z) (𝓝 0) := by
    simpa only [← ht,mul_zero,zero_mul,sqrt_zero] using hc.continuousWithinAt (s := S) (x := z) |>.tendsto
  have he : Tendsto (fun y : ℝ × Velocity => gradient (u y.1) y.2 - gradient (u 0) y.2)
      (𝓝[S] z) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
    have ht' : z.1 < 1 := by rw [← ht]; exact zero_lt_one
    have hnear : ∀ᶠ y in 𝓝[S] z, y.1 < 1 :=
      (continuous_fst.continuousWithinAt : ContinuousWithinAt
        (fun y : ℝ × Velocity => y.1) S z).tendsto.eventually (gt_mem_nhds ht')
    filter_upwards [hnear,self_mem_nhdsWithin] with y hy hy'
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (sqrt_le_sqrt (ha y.1 ⟨hy'.1,hy.le⟩ y.2))
  have h₀ : Continuous (fun y : ℝ × Velocity => gradient (u 0) y.2) :=
    (initial_gradient_diff hi).continuous.comp continuous_snd
  simpa only [ContinuousWithinAt,sub_add_cancel,zero_add,← ht] using
    he.add (h₀.continuousWithinAt (s := S) (x := z)).tendsto

theorem score_continuous_of_local_norms (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0)) (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hu := h.local_upper_of_local_norms hi hb
  have hp (t : ℝ) (ht : 0 ≤ t) : ∀ v, 0 < u t v := by
    obtain ⟨_,_,_,_,hg⟩ := h.profiles_of_local_upper hi (h.mass_of_local_upper hi hs hu) hu t ht
    exact (hg t ht le_rfl).pos
  have hd (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ (u t) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.differentiable
    exact (h.space t ht).differentiable (by simp)
  have hc := h.continuous.inv₀ (fun z hz => (hp z.1 hz.1 z.2).ne')
  refine (hc.smul (h.gradient_continuous_of_local_norms hi hs hb)).congr ?_
  intro z hz
  change logGradient (u z.1) z.2 = (u z.1 z.2)⁻¹ • gradient (u z.1) z.2
  rw [gradient_eq_density_smul_logGradient (hd _ hz.1) (hp _ hz.1),
    inv_smul_smul₀ (hp _ hz.1 z.2).ne']

end FengWangKac.IsClassicalLandauSolution
