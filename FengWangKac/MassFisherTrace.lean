import FengWangKac.MassFisherInitial

/-!
# Continuity of the absolute gradient from coefficient bounds

Bounds on the diffusion over the first unit of time suffice. For a
given velocity, joint continuity bounds the density on a surrounding
compact cylinder. The affine comparison then gives a uniform gradient
estimate there up to time zero.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.MassFisher

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {C c : ℝ}

theorem initial_gradient (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (hC : 0 < C) (hc : 0 < c)
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, Moment.Coefficients (u t) C c) (b : ℝ) :
    ∃ A > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ‖v‖ ≤ b →
      ‖gradient (u t) v - gradient (u 0) v‖ ^ 2 ≤ A * t * bracket v ^ 6 := by
  let R := max 4 (2*b)
  have hR : 4 ≤ R := le_max_left _ _
  obtain ⟨K,hK⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall (0:Velocity) R)).exists_bound_of_continuousOn
      (h.continuous.mono (fun z hz => ⟨hz.1.1,mem_univ _⟩))
  obtain ⟨A,hA,he⟩ := gradient_difference_bound a
    (zero_lt_one.trans_le (le_max_left 1 K)) hC hc
  refine ⟨A,hA,?_⟩
  intro t ht v hv
  rcases ht.1.eq_or_lt with rfl | ht'
  · simp
  have hb : 2*b ≤ R := le_max_right _ _
  refine he u σ hi h hs R t hR ht' ht.2 ?_ (fun s hx => ha s ⟨hx.1,hx.2.trans ht.2⟩) v
    (by linarith)
  intro s hx w hw
  have hK' := hK (s,w) ⟨⟨hx.1,hx.2.trans ht.2⟩,by simpa using hw⟩
  exact (le_abs_self _).trans (hK'.trans (le_max_right _ _))

theorem gradient_continuous (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (hC : 0 < C) (hc : 0 < c)
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, Moment.Coefficients (u t) C c) :
    ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  let S := Ici (0:ℝ) ×ˢ (univ : Set Velocity)
  intro z hz
  have ht : 0 ≤ z.1 := hz.1
  rcases ht.eq_or_lt with ht | ht
  case inr =>
    exact ((Bernstein.smooth_joint_gradient hs).continuousOn.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show z ∈ Ioi 0 ×ˢ univ from
        ⟨ht,mem_univ _⟩))).continuousWithinAt
  obtain ⟨A,_,he⟩ := initial_gradient h hi hs hC hc ha (‖z.2‖+1)
  have hbr : Continuous bracket := by unfold bracket; fun_prop
  have hcont : Continuous (fun y : ℝ × Velocity => √(A * y.1 * bracket y.2 ^ 6)) :=
    ((continuous_const.mul continuous_fst).mul ((hbr.comp continuous_snd).pow 6)).sqrt
  have htend : Tendsto (fun y : ℝ × Velocity => √(A * y.1 * bracket y.2 ^ 6))
      (𝓝[S] z) (𝓝 0) := by
    simpa only [← ht,mul_zero,zero_mul,sqrt_zero] using
      hcont.continuousWithinAt (s := S) (x := z) |>.tendsto
  have hg : Tendsto (fun y : ℝ × Velocity => gradient (u y.1) y.2 - gradient (u 0) y.2)
      (𝓝[S] z) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
    have ht' : z.1 < 1 := by rw [← ht]; exact zero_lt_one
    have hnear : ∀ᶠ y in 𝓝[S] z, y.1 < 1 :=
      (continuous_fst.continuousWithinAt : ContinuousWithinAt
        (fun y : ℝ × Velocity => y.1) S z).tendsto.eventually (gt_mem_nhds ht')
    have hb : ∀ᶠ y in 𝓝[S] z, ‖y.2‖ < ‖z.2‖+1 :=
      (continuous_snd.norm.continuousWithinAt : ContinuousWithinAt
        (fun y : ℝ × Velocity => ‖y.2‖) S z).tendsto.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [hnear,hb,self_mem_nhdsWithin] with y hy hb' hy'
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (sqrt_le_sqrt (he y.1 ⟨hy'.1,hy.le⟩ y.2 hb'.le))
  have h₀ : Continuous (fun y : ℝ × Velocity => gradient (u 0) y.2) :=
    (InitialBernstein.initial_gradient_diff hi).continuous.comp continuous_snd
  simpa only [ContinuousWithinAt,sub_add_cancel,zero_add,← ht] using
    hg.add (h₀.continuousWithinAt (s := S) (x := z)).tendsto

end FengWangKac.MassFisher
