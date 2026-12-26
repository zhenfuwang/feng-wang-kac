import FengWangKac.HigherTrace
import FengWangKac.HigherTraceDifference

/-!
# Recovering the ordinary and logarithmic gradient traces

The local ratio estimate gives uniform convergence of the spatial
difference quotients on a neighborhood of each initial point. The
gradient is consequently continuous there. Dividing by the positive
density gives continuity of the score on the same closed half-space.
-/

noncomputable section
open Real Metric Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.HessianRatioTrace
open Bernstein Higher

variable {u : ℝ → Velocity → ℝ} {a : InitialBounds} {I : ℝ}
  {σ : ℝ → Velocity → DiffusionFrame}

private theorem derivatives (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (t : ℝ) (ht : 0 ≤ t) :
    Differentiable ℝ (u t) ∧ Differentiable ℝ (logGradient (u t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · refine ⟨?_,hi.gradient_diff⟩
    simpa only [logDensity,exp_log (hi.pos _)] using hi.log_diff.exp
  have hd : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  have hl : ContDiff ℝ ∞ (logDensity (u t)) := hd.log fun x => (hp _ ht.le x).ne'
  exact ⟨hd.differentiable (by simp),(smooth_gradient hl).differentiable (by simp)⟩

private theorem direction_continuous (htr : HessianRatioTrace u I)
    (hi : InitialDensity a (u 0)) (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (i : Fin 3) :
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
  obtain ⟨δ,hδ,C,hC,hb⟩ := htr.local_second_bound hi h.continuous hp (R+1)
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
    ((h.continuous.comp hT.continuousOn (fun _ hy => ⟨hy.1,mem_univ _⟩)).sub
      h.continuous).div_const _
  have herr (y : ℝ × Velocity) (hy : y ∈ S) (hδ' : y.1 ≤ δ) (hR : ‖y.2‖ ≤ R) :
      dist (A y) (g y) < ε / 3 := by
    obtain ⟨hd,hg⟩ := derivatives hi hs hp _ hy.1
    exact (coordinate_error hd (hp _ hy.1) hg hC i (hb _ ⟨hy.1,hδ'⟩ i i)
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

theorem gradient_continuous (htr : HessianRatioTrace u I)
    (hi : InitialDensity a (u 0)) (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) :
    ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hcoord : ContinuousOn (fun z : ℝ × Velocity => fun i : Fin 3 =>
      gradient (u z.1) z.2 i) (Ici 0 ×ˢ univ) := by
    apply continuousOn_pi.mpr
    intro i
    simpa only [← gradient_inner, basis, EuclideanSpace.inner_single_right,starRingEnd_apply,
      star_trivial,one_mul] using htr.direction_continuous hi h hs hp i
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn hcoord

theorem score_continuous (htr : HessianRatioTrace u I)
    (hi : InitialDensity a (u 0)) (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hc := h.continuous.inv₀ (fun z hz => (hp z.1 hz.1 z.2).ne')
  refine (hc.smul (htr.gradient_continuous hi h hs hp)).congr ?_
  intro z hz
  change logGradient (u z.1) z.2 = (u z.1 z.2)⁻¹ • gradient (u z.1) z.2
  rw [gradient_eq_density_smul_logGradient (derivatives hi hs hp z.1 hz.1).1 (hp _ hz.1),
    inv_smul_smul₀ (hp _ hz.1 z.2).ne']

end FengWangKac.HessianRatioTrace
