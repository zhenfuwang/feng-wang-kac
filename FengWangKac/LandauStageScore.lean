import FengWangKac.LandauStageTrace
import FengWangKac.LandauControlTrace

/-! # Continuity of the initial score with dynamics restricted in time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Flow
open HessianRatioTrace

private theorem quotient (h : Flow S u σ) (hi : Admissible a (u 0))
    (hb : ∀ t, 0 < t → ∀ i x, |secondPartial (u t) i i x| ≤ M)
    (ht : 0 ≤ t) (i : Fin 3) (v : Velocity) (hr : r ∈ Ioc (0:ℝ) 1) :
    dist ((u t (v+r • basis i) - u t v) / r) (D (basis i) (u t) v) ≤
      max M (InitialBernstein.curvatureBound a)*r := by
  rcases ht.eq_or_lt with rfl|ht
  · exact (initial_quotient hi.toInitialControl i v hr.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le)
  have hd := h.regular t ht
  have hl : ContDiff ℝ ∞ (logDensity (u t)) := hd.log fun x => (h.pos _ ht.le x).ne'
  have hc := (InitialBernstein.curvatureBound_pos a).le.trans (le_max_right M _)
  exact coordinate_error (hd.differentiable (by simp)) (h.pos _ ht.le)
    ((smooth_gradient hl).differentiable (by simp)) hc i
    (fun x _ => (hb t ht i x).trans (le_max_left _ _)) le_rfl hr

private theorem direction_continuous
    (hb : ∀ t, 0 < t → ∀ i x, |secondPartial (u t) i i x| ≤ M)
    (hi : Admissible a (u 0)) (h : Flow S u σ)
    (i : Fin 3) :
    ContinuousOn (fun z : ℝ × Velocity => D (basis i) (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  let S := Ici (0 : ℝ) ×ˢ (univ : Set Velocity)
  let g := fun z : ℝ × Velocity => D (basis i) (u z.1) z.2
  intro z hz
  have ht : 0 ≤ z.1 := hz.1
  rcases ht.eq_or_lt with ht | ht
  case inr =>
    exact ((smooth_at (smooth_orderedDerivative h.smooth [basis i]) ht z.2).continuousAt).continuousWithinAt
  change Tendsto g (𝓝[S] z) (𝓝 (g z))
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let C := max M (InitialBernstein.curvatureBound a)
  have hC : 0 ≤ C := (InitialBernstein.curvatureBound_pos a).le.trans (le_max_right _ _)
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
  have herr (y : ℝ × Velocity) (hy : y ∈ S) :
      dist (A y) (g y) < ε / 3 :=
    (quotient h hi hb hy.1 i y.2 ⟨hr,min_le_left _ _⟩).trans_lt hsmall
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp (hA z hz).tendsto _ he]
    with y hy hclose
  have hyerr := herr y hy
  rw [dist_comm] at hyerr
  linarith only [hyerr,herr z hz,hclose,dist_triangle (g y) (A y) (g z),
    dist_triangle (A y) (A z) (g z)]

theorem gradient_continuous
    (hb : ∀ t, 0 < t → ∀ i x, |secondPartial (u t) i i x| ≤ M)
    (hi : Admissible a (u 0)) (h : Flow S u σ) :
    ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hcoord : ContinuousOn (fun z : ℝ × Velocity => fun i : Fin 3 =>
      gradient (u z.1) z.2 i) (Ici 0 ×ˢ univ) := by
    apply continuousOn_pi.mpr
    intro i
    simpa only [← gradient_inner, basis, EuclideanSpace.inner_single_right,starRingEnd_apply,
      star_trivial,one_mul] using direction_continuous hb hi h i
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn hcoord

theorem score_continuous
    (hb : ∀ t, 0 < t → ∀ i x, |secondPartial (u t) i i x| ≤ M)
    (hi : Admissible a (u 0)) (h : Flow S u σ) :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hc := h.continuous.inv₀ (fun z hz => (h.pos z.1 hz.1 z.2).ne')
  refine (hc.smul (gradient_continuous hb hi h)).congr ?_
  intro z hz
  change logGradient (u z.1) z.2 = (u z.1 z.2)⁻¹ • gradient (u z.1) z.2
  have hd : Differentiable ℝ (u z.1) := by
    rcases (show 0 ≤ z.1 from hz.1).eq_or_lt with he|he
    · rw [← he]
      exact hi.differentiable
    exact (h.regular _ he).differentiable (by simp)
  rw [gradient_eq_density_smul_logGradient hd (h.pos _ hz.1),
    inv_smul_smul₀ (h.pos _ hz.1 z.2).ne']

end Flow

end Stage

end Landau

end FengWangKac
