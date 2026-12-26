import FengWangKac.OrderedTraceInterpolation

/-!
# A one-sided initial trace on the highest ordered tensor

The scaled bound only needs to hold on each velocity ball for a short
positive time. The time can depend on the ball. This weaker condition
follows from continuity of just the highest normalized square and a
strict upper bound on its initial values.
-/

noncomputable section
open Set Metric Real
open scoped ContDiff

namespace FengWangKac.Ordered
open Higher HigherBernstein

def UpperTrace (m : ℕ) (u : ℝ → Velocity → ℝ) (P : ℝ) : Prop :=
  ∀ R : ℝ, ∃ δ > (0 : ℝ), ∀ t, 0 < t → t ≤ δ → ∀ v, ‖v‖ ≤ R →
    scaled m u t v ≤ P

variable {u : ℝ → Velocity → ℝ} {m : ℕ} {P Q : ℝ}

theorem UpperTrace.mono (h : UpperTrace m u P) (hp : P ≤ Q) : UpperTrace m u Q := by
  intro R
  obtain ⟨δ,hδ,hb⟩ := h R
  exact ⟨δ,hδ,fun t ht ht' v hv => (hb t ht ht' v hv).trans hp⟩

theorem UpperTrace.of_continuous (hr : Trace m u) (hi : ∀ v, scaled m u 0 v < P) :
    UpperTrace m u P := by
  let W := fun z : ℝ × Velocity => scaled m u (max z.1 0) z.2
  have hc : Continuous W := by
    have hb : Continuous bracket := by unfold bracket; fun_prop
    have hm : Continuous (fun z : ℝ × Velocity => (max z.1 0,z.2)) := by fun_prop
    exact (hr.comp_continuous hm (fun z => ⟨le_max_right z.1 (0:ℝ),mem_univ _⟩)).div
      ((hb.comp continuous_snd).pow (2*m)) fun z => pow_ne_zero _ (bracket_pos _).ne'
  intro R
  have he : ({0} : Set ℝ) ×ˢ closedBall (0 : Velocity) R ⊆ W ⁻¹' Iio P := by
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
  have hw : W (t,v) < P := hUV (show (t,v) ∈ U ×ˢ V from ⟨htU,hvV⟩)
  simpa only [W,max_eq_left ht.le] using hw.le


theorem UpperTrace.bounded (h : UpperTrace m u P)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v)
    (hi : ∀ v, scaled m u 0 v ≤ Q) : BoundedOrder m u := by
  intro R
  obtain ⟨δ,hδ,hb⟩ := h R
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := δ)).prod
    (isCompact_closedBall (0 : Velocity) R)).exists_bound_of_continuousOn
      (hc.mono fun _ hz => ⟨hz.1.1,mem_univ _⟩)
  let B := max P Q
  have hB : 0 ≤ B := (scaled_nonneg m u 0 0).trans ((hi 0).trans (le_max_right _ _))
  refine ⟨δ,hδ,√(B * (1+R^2)^m * M^2),sqrt_nonneg _,?_⟩
  intro t ht I hI v hv
  have hm : scaled m u t v ≤ B := by
    rcases ht.1.eq_or_lt with rfl | ht₀
    · exact (hi v).trans (le_max_right _ _)
    exact (hb t ht₀ ht.2 v hv).trans (le_max_left _ _)
  have hMv : u t v ≤ M := by
    have hx : v ∈ closedBall (0 : Velocity) R := by
      simpa only [mem_closedBall,dist_zero_right] using hv
    have hn : ‖u t v‖ ≤ M := hM (t,v) ⟨ht,hx⟩
    rwa [Real.norm_of_nonneg (hp _ ht.1 v).le] at hn
  have hbr : bracket v ^ (2*m) ≤ (1+R^2)^m := by
    rw [pow_mul,bracket_sq]
    gcongr
  have hx := hp _ ht.1 v
  have hv' := bracket_pos v
  rw [scaled,ratio,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at hm
  refine (word_le hI _ v).trans (sqrt_le_sqrt (hm.trans ?_))
  gcongr

theorem ratio_continuous_positive (m : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) :
    ContinuousOn (fun z : ℝ × Velocity => ratio m (u z.1) z.2) (Ioi 0 ×ˢ univ) := by
  have hs : ContinuousOn (fun z : ℝ × Velocity => orderedSquare m (u z.1) z.2)
      (Ioi 0 ×ˢ univ) := by
    unfold orderedSquare
    exact continuousOn_finset_sum _ fun I _ =>
      (smooth_orderedDerivative hu ((List.ofFn I).map basis)).continuousOn.pow 2
  exact hs.div (hu.continuousOn.pow 2) fun z hz => pow_ne_zero _ (hp z.1 hz.1 z.2).ne'

end FengWangKac.Ordered
