import FengWangKac.HigherTraceMaximum
import FengWangKac.HigherCoupling

/-!
# A one-sided initial bound on the normalized Hessian

Each velocity ball can have its own initial interval. The bound is
uniform in the radius. No Hessian value on the initial slice is used
by the positive-time maximum argument.
-/

noncomputable section
open Set Metric Real
open scoped ContDiff

namespace FengWangKac

def HessianRatioTrace (u : ℝ → Velocity → ℝ) (I : ℝ) : Prop :=
  ∀ R : ℝ, ∃ δ > (0 : ℝ), ∀ t, 0 < t → t ≤ δ → ∀ v, ‖v‖ ≤ R →
    hessianRatio (u t) v / bracket v ^ 4 ≤ I

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {χ : Velocity → ℝ} {C D c G I T : ℝ}

/-- The continuity formulation implies the one-sided formulation with
arbitrarily small slack. -/
theorem HessianRatioTrace.of_continuous
    (hr : ContinuousOn (fun z : ℝ × Velocity => hessianRatio (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hi : ∀ v, hessianRatio (u 0) v / bracket v ^ 4 < I) :
    HessianRatioTrace u I := by
  let W := fun z : ℝ × Velocity => hessianRatio (u (max z.1 0)) z.2 / bracket z.2 ^ 4
  have hc : Continuous W := by
    have hb : Continuous bracket := by unfold bracket; fun_prop
    have hm : Continuous (fun z : ℝ × Velocity => (max z.1 0,z.2)) := by fun_prop
    exact (hr.comp_continuous hm (fun z => ⟨le_max_right z.1 (0:ℝ),mem_univ _⟩)).div
      ((hb.comp continuous_snd).pow 4) fun z => pow_ne_zero _ (bracket_pos _).ne'
  intro R
  have he : ({0} : Set ℝ) ×ˢ closedBall (0 : Velocity) R ⊆ W ⁻¹' Iio I := by
    rintro ⟨t,v⟩ ⟨ht,_⟩
    change t = 0 at ht
    simpa only [W,mem_preimage,mem_Iio,ht,max_self] using hi v
  obtain ⟨U,V,hU,_,h₀,hb,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (isOpen_Iio.preimage hc) he
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h₀ (mem_singleton _)))
  refine ⟨r/2, by positivity, ?_⟩
  intro t ht ht' v hv
  have htU : t ∈ U := hrU (by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg ht.le]
    linarith)
  have hvV : v ∈ V := hb (by simpa only [mem_closedBall,dist_zero_right] using hv)
  have hw : W (t,v) < I := hUV (show (t,v) ∈ U ×ˢ V from ⟨htU,hvV⟩)
  simpa only [W,max_eq_left ht.le] using hw.le

namespace Higher

theorem ratio_continuous_positive
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) :
    ContinuousOn (fun z : ℝ × Velocity => hessianRatio (u z.1) z.2) (Ioi 0 ×ˢ univ) := by
  have hs : ContinuousOn (fun z : ℝ × Velocity => hessianSquare (u z.1) z.2)
      (Ioi 0 ×ˢ univ) := by
    unfold hessianSquare
    exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
      (smooth_orderedDerivative hu [basis i,basis j]).continuousOn.pow 2
  exact hs.div (hu.continuousOn.pow 2) fun z hz => pow_ne_zero _ (hp z.1 hz.1 z.2).ne'

theorem coupled_hessian_of_trace (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (htrace : HessianRatioTrace u I)
    (hgrad : ∀ t, 0 < t → t ≤ T → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hC : 0 ≤ C) (hc : 0 < c) (hI : 0 ≤ I)
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hr : ∀ v, χ v ∈ Icc (0 : ℝ) 1)
    (htop : ∀ t, 0 < t → t ≤ T → ∀ v, 0 < χ v →
      scoreOperator (σ t v) (logGradient (u t) v) (weightedHessian χ u) t v ≤
        C * (hessianRatio (u t) v / bracket v ^ 4 + 1) / bracket v)
    (hlow : ∀ t, 0 < t → t ≤ T → ∀ v,
      scoreOperator (σ t v) (logGradient (u t) v) (weightedScore u) t v ≤
        (-c * (hessianRatio (u t) v / bracket v ^ 4) + D) / bracket v)
    (hT : 0 < T) (v : Velocity) (hv : χ v = 1) :
    hessianRatio (u T) v / bracket v ^ 4 ≤ max I (C + (C+1)/c * D) + (C+1)/c * G^2 := by
  let Z := weightedHessian χ u
  let V := weightedScore u
  let W := fun t x => hessianRatio (u t) x / bracket x ^ 4
  have h₂ := weightedCutoff_smooth 2 hχ
  have h₁ := weightedCutoff_smooth 1 (χ := 1) contDiff_const
  have hz : ContinuousOn (Function.uncurry Z) (Ioi 0 ×ˢ univ) :=
    (h₂.continuous.comp continuous_snd).continuousOn.mul (ratio_continuous_positive hu hp)
  have hw : ContinuousOn (Function.uncurry V) (Ioi 0 ×ˢ univ) :=
    (h₁.continuous.comp continuous_snd).continuousOn.mul ((smooth_score hu hp).continuousOn.norm.pow 2)
  have hle (t : ℝ) (x : Velocity) : Z t x ≤ W t x := by
    rw [show Z = weightedHessian χ u from rfl, weightedHessian_eq]
    exact mul_le_of_le_one_left (div_nonneg (ratio_nonnegative _ _) (by positivity)) (hr x).2
  have he : Z T v = W T v := by
    unfold Z W
    rw [weightedHessian_eq,hv,one_mul]
  change W T v ≤ _
  rw [← he]
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hzero (t : ℝ) (x : Velocity) (hx : R < ‖x‖) : Z t x = 0 := by
    have hh : χ x = 0 := by
      by_contra hn
      have hmem := hR (subset_tsupport χ (show x ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall,dist_zero_right] at hmem
      exact hx.not_ge hmem
    simp only [Z, weightedHessian_eq, hh, zero_mul]
  obtain ⟨δ,hδ,hi⟩ := htrace R
  have ha : 0 < min δ T := lt_min hδ hT
  have hstart (x : Velocity) : Z (min δ T) x ≤ I := by
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact (hle _ _).trans (hi _ ha (min_le_left _ _) x hx)
    · rw [hzero _ _ hx]
      exact hI
  refine localized_estimate_from_positive (Z := Z) (V := V) (W := W) σ
    (fun t => logGradient (u t)) hC hc hI hz hw ?_ ?_ ⟨R,fun t _ => hzero t⟩
    ⟨_,⟨ha,min_le_right _ _⟩,hstart⟩ (fun t ht x => weightedScore_range (hgrad t ht.1 ht.2 x))
    (fun t _ => hle t) ?_ (fun t ht => hlow t ht.1 ht.2) v
  · intro t ht
    have hf : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space hu ht
    have hg : ContDiff ℝ ∞ (bernsteinX (u t)) :=
      Bernstein.smooth_space ((smooth_score hu hp).norm_sq ℝ) ht
    have hh : (1+1 : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
    exact ⟨(h₂.mul (ratio_smooth hf (hp t ht))).of_le hh, (h₁.mul hg).of_le hh⟩
  · intro t ht x
    have dh : DifferentiableAt ℝ (fun s => hessianRatio (u s) x) t :=
      (square_time hu ht x).div ((h.time t ht x).pow 2) (pow_ne_zero _ (hp t ht x).ne')
    have di : DifferentiableAt ℝ (fun s : ℝ => (s,x)) t := by fun_prop
    have dg : DifferentiableAt ℝ (fun s => bernsteinX (u s) x) t :=
      ((Bernstein.smooth_at ((smooth_score hu hp).norm_sq ℝ) ht x).differentiableAt
        (by simp)).comp t (f := fun s => (s,x)) di
    exact ⟨dh.const_mul _, dg.const_mul _⟩
  · intro t ht x hpos
    have hχx : 0 < χ x := lt_of_le_of_ne (hr x).1 fun heq => by
      simp only [Z, weightedHessian_eq, ← heq, zero_mul, lt_self_iff_false] at hpos
    exact htop t ht.1 ht.2 x hχx

end Higher
end FengWangKac
