import FengWangKac.OrderedTraceBasic

/-!
# Recovery of continuous lower jets

A local bound on the top ordered partials controls all orders below it.
On the closed cylinder the forward difference quotients of each lower
partial then approximate its first derivatives uniformly near time zero.
This does not assume the existence of any limit of the highest tensor.
-/

noncomputable section
open Real Metric Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Ordered
open Bernstein Higher HigherBernstein

variable {u : ℝ → Velocity → ℝ} {m k : ℕ} {P Q : ℝ}

private theorem mean_direction {f : Velocity → ℝ} (hd : Differentiable ℝ f)
    (v w : Velocity) {h : ℝ} (hh : 0 < h) :
    ∃ r ∈ Ioo 0 h, D w f (v + r • w) = (f (v+h • w) - f v) / h := by
  let g := fun s : ℝ => f (v+s • w)
  have hder (s : ℝ) : HasDerivAt g (D w f (v+s • w)) s := by
    have hline : HasDerivAt (fun r : ℝ => v+r • w) w s := by
      simpa using ((hasDerivAt_id' s).smul_const w).const_add v
    exact (hd _).hasFDerivAt.comp_hasDerivAt s hline
  have hg : Differentiable ℝ g := fun s => (hder s).differentiableAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope g hh hg.continuous.continuousOn hg.differentiableOn
  refine ⟨r,hr,?_⟩
  simpa only [(hder r).deriv, g, zero_smul, add_zero, sub_zero] using he


private theorem coordinate_error {f : Velocity → ℝ} (hd : Differentiable ℝ f)
    (i : Fin 3) (hj : Differentiable ℝ (D (basis i) f)) {C R : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖x‖ ≤ R+1 → |D (basis i) (D (basis i) f) x| ≤ C)
    {v : Velocity} (hv : ‖v‖ ≤ R) {h : ℝ} (hh : h ∈ Ioc 0 1) :
    dist ((f (v+h • basis i) - f v) / h) (D (basis i) f v) ≤ C * h := by
  obtain ⟨s,hs,h₁⟩ := mean_direction hd v (basis i) hh.1
  obtain ⟨r,hr,h₂⟩ := mean_direction hj v (basis i) hs.1
  have hy : ‖v+r • basis i‖ ≤ R+1 := by
    refine (norm_add_le _ _).trans (add_le_add hv ?_)
    rw [norm_smul,Real.norm_of_nonneg hr.1.le,norm_basis,mul_one]
    exact hr.2.le.trans (hs.2.le.trans hh.2)
  rw [← h₁, Real.dist_eq, ← (eq_div_iff hs.1.ne').mp h₂, abs_mul, abs_of_pos hs.1]
  exact mul_le_mul (hb _ hy) hs.2.le hs.1.le hC


private theorem direction_continuous
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hj : ∀ t, 0 ≤ t → Jets 2 (u t)) (hb' : BoundedOrder 2 u) (i : Fin 3) :
    ContinuousOn (fun z : ℝ × Velocity => D (basis i) (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  let S := Ici (0 : ℝ) ×ˢ (univ : Set Velocity)
  let g := fun z : ℝ × Velocity => D (basis i) (u z.1) z.2
  intro z hz
  have ht : 0 ≤ z.1 := hz.1
  rcases ht.eq_or_lt with ht | ht
  case inr =>
    exact ((smooth_at (smooth_orderedDerivative hs [basis i]) ht z.2).continuousAt).continuousWithinAt
  change Tendsto g (𝓝[S] z) (𝓝 (g z))
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let R := ‖z.2‖ + 1
  obtain ⟨δ,hδ,C,hC,hb⟩ := hb' (R+1)
  have he : 0 < ε / 3 := by positivity
  let r := min 1 (ε / 3 / (C+1))
  have hr : 0 < r := by unfold r; positivity
  have hsmall : C * r < ε/3 := by
    have hle : (C + 1) * r ≤ ε/3 :=
      (le_div_iff₀' (by positivity : 0 < C+1)).mp (min_le_right _ _)
    linarith
  let T := fun y : ℝ × Velocity => (y.1,y.2 + r • basis i)
  let A := fun y : ℝ × Velocity => (u y.1 (T y).2 - u y.1 y.2) / r
  have hT : Continuous T := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hA : ContinuousOn A S :=
    ((hc.comp hT.continuousOn (fun _ hy => ⟨hy.1,mem_univ _⟩)).sub
      hc).div_const _
  have herr (y : ℝ × Velocity) (hy : y ∈ S) (hδ' : y.1 ≤ δ) (hR : ‖y.2‖ ≤ R) :
      dist (A y) (g y) < ε / 3 := by
    have hd := hj y.1 hy.1
    exact (coordinate_error (f := u y.1) (hd [] (by simp)) i (hd [i] (by simp)) hC
      (hb _ ⟨hy.1,hδ'⟩ [i,i] rfl)
      hR ⟨hr,min_le_left _ _⟩).trans_lt hsmall
  have hR : ‖z.2‖ < R := lt_add_one _
  have hδ' : z.1 < δ := ht ▸ hδ
  have hx : ∀ᶠ y in 𝓝[S] z, ‖y.2‖ < R :=
    (continuous_snd.norm.continuousWithinAt : ContinuousWithinAt
      (fun y : ℝ × Velocity => ‖y.2‖) S z).tendsto.eventually (gt_mem_nhds hR)
  have hs' : ∀ᶠ y in 𝓝[S] z, y.1 < δ :=
    (continuous_fst.continuousWithinAt : ContinuousWithinAt
      (fun y : ℝ × Velocity => y.1) S z).tendsto.eventually (gt_mem_nhds hδ')
  filter_upwards [hx,hs',self_mem_nhdsWithin,Metric.tendsto_nhds.mp (hA z hz).tendsto _ he]
    with y hy ht' hy' hclose
  have hyerr := herr y hy' ht'.le hy.le
  rw [dist_comm] at hyerr
  linarith only [hyerr,herr z hz hδ'.le hR.le,hclose,dist_triangle (g y) (A y) (g z),
    dist_triangle (A y) (A z) (g z)]


/-- Joint continuity of every strictly lower component. -/
theorem BoundedOrder.continuous (hb : BoundedOrder m u)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hj : Jets m (u 0)) (I : Word) (hi : I.length < m) :
    ContinuousOn (fun z : ℝ × Velocity => partialD I (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hd (t) (ht : 0 ≤ t) : Jets m (u t) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hj
    exact jets_of_smooth _ (smooth_space hs ht)
  induction I with
  | nil => exact hc
  | cons i I ih =>
    simp only [List.length_cons] at hi
    let g := fun t => partialD I (u t)
    have hj' (t) (ht : 0 ≤ t) : Jets 2 (g t) := by
      intro J hJ
      unfold g
      rw [← derivative_append]
      exact hd t ht _ (by rw [List.length_append]; omega)
    have hb' : BoundedOrder 2 g := by
      intro R
      obtain ⟨δ,hδ,C,hC,h⟩ := hb.mono hc hd (show I.length + 2 ≤ m by omega) R
      refine ⟨δ,hδ,C,hC,?_⟩
      intro t ht J hJ v hv
      unfold g
      rw [← derivative_append]
      exact h t ht _ (by rw [List.length_append]; omega) v hv
    exact direction_continuous (u := g) (ih (by omega))
      (smooth_orderedDerivative hs (I.map basis)) hj' hb' i

theorem UpperTrace.lower (h : UpperTrace m u P)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (hj : Jets m (u 0))
    (hi : ∀ v, scaled m u 0 v ≤ Q) (hk : k < m) : Trace k u := by
  have hb := h.bounded hc hp hi
  have hsq : ContinuousOn (fun z : ℝ × Velocity => orderedSquare k (u z.1) z.2)
      (Ici 0 ×ˢ univ) := by
    unfold orderedSquare
    exact continuousOn_finset_sum _ fun I _ =>
      (hb.continuous hc hs hj (List.ofFn I) (by simpa using hk)).pow 2
  exact hsq.div (hc.pow 2) fun z hz => pow_ne_zero _ (hp z.1 hz.1 z.2).ne'

end FengWangKac.Ordered
