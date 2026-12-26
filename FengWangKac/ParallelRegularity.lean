import FengWangKac.ParallelFlux
import FengWangKac.FluxRewriteScore

/-!
# Extending the parallel field across zero variance

A positive lower bound on the covariance trace protects the denominator
on the good region. Adding a smooth correction strictly below that lower
bound gives a global C¹ test. The field and its derivatives are unchanged
on a neighborhood of every good configuration.
-/

noncomputable section
open MeasureTheory Real Filter Finset
open scoped InnerProductSpace Topology

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {R c δ : ℝ}

theorem contDiff_weight : ContDiff ℝ 1 weight := by
  have hb : ContDiff ℝ 1 bracket :=
    (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).sqrt
      (fun v => by dsimp; positivity)
  exact (hb.pow 3).inv (fun v => pow_ne_zero _ (bracket_pos v).ne')

theorem contDiff_particleWeights (i : Fin N) :
    ContDiff ℝ 1 (fun V : Configuration N => particleWeights V i) :=
  contDiff_weight.comp (contDiff_apply ℝ Velocity i)

theorem contDiff_weightTotal : ContDiff ℝ 1 (weightTotal (N := N)) :=
  ContDiff.sum fun i _ => contDiff_particleWeights i

theorem contDiff_velocityCenter (hN : 0 < N) : ContDiff ℝ 1 (velocityCenter (N := N)) :=
  (contDiff_weightTotal.inv (fun V => (weightTotal_pos hN V).ne')).smul
    (ContDiff.sum fun i _ => (contDiff_particleWeights i).smul (contDiff_apply ℝ Velocity i))

theorem contDiff_weightedSpread (hN : 0 < N) : ContDiff ℝ 1 (weightedSpread (N := N)) :=
  ContDiff.sum fun i _ => (contDiff_particleWeights i).mul
    (ContDiff.norm_sq ℝ ((contDiff_apply ℝ Velocity i).sub (contDiff_velocityCenter hN)))

theorem contDiff_slopeNumerator (hN : 0 < N) (hJ : ContDiff ℝ 1 (smallMeanFlux f R)) :
    ContDiff ℝ 1 (slopeNumerator (N := N) f R) := by
  have hx (i : Fin N) : ContDiff ℝ 1 (fun V : Configuration N => smallMeanFlux f R (V i)) :=
    hJ.comp (contDiff_apply ℝ Velocity i)
  exact ((contDiff_velocityCenter hN).inner ℝ (ContDiff.sum fun i _ => hx i)).sub
    (ContDiff.sum fun i _ => (contDiff_apply ℝ Velocity i).inner ℝ (hx i))

private def safeSpread (c : ℝ) (V : Configuration N) :=
  weightedSpread V + smoothTransition (1 - weightedSpread V / (c * N / 2))

private theorem safeSpread_pos (c : ℝ) (V : Configuration N) : 0 < safeSpread c V := by
  unfold safeSpread
  rcases (weightedSpread_nonneg V).eq_or_lt with h | h
  · rw [← h, zero_div, sub_zero, smoothTransition.one_of_one_le le_rfl, zero_add]
    exact one_pos
  · exact add_pos_of_pos_of_nonneg h (smoothTransition.nonneg _)

private theorem contDiff_safeSpread (hN : 0 < N) (c : ℝ) :
    ContDiff ℝ 1 (safeSpread (N := N) c) :=
  (contDiff_weightedSpread hN).add (smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_weightedSpread hN).div_const _)))

/-- A global extension coinciding locally with the parallel flux at all
configurations satisfying the covariance gap. -/
def smoothParallelFlux (f : Velocity → ℝ) (R c : ℝ) (i : Fin N) (V : Configuration N) :=
  particleWeights V i •
    ((weightTotal V)⁻¹ • (-(∑ j, smallMeanFlux f R (V j))) +
      ((safeSpread c V)⁻¹ * slopeNumerator f R V) • (V i - velocityCenter V))

theorem contDiff_smoothParallelFlux (hN : 0 < N) (hJ : ContDiff ℝ 1 (smallMeanFlux f R))
    (c : ℝ) (i : Fin N) : ContDiff ℝ 1 (smoothParallelFlux f R c i) := by
  have hm : ContDiff ℝ 1 (fun V : Configuration N => ∑ j, smallMeanFlux f R (V j)) :=
    ContDiff.sum fun j _ => hJ.comp (contDiff_apply ℝ Velocity j)
  have hq := (contDiff_safeSpread hN c).inv (fun V => (safeSpread_pos c V).ne')
  exact (contDiff_particleWeights i).smul
    (((contDiff_weightTotal.inv (fun V => (weightTotal_pos hN V).ne')).smul hm.neg).add
      ((hq.mul (contDiff_slopeNumerator hN hJ)).smul
        ((contDiff_apply ℝ Velocity i).sub (contDiff_velocityCenter hN))))

theorem smoothParallelFlux_eq (f : Velocity → ℝ) (R : ℝ) (hN : 0 < N)
    (hc : 0 < c) {V : Configuration N}
    (hk : c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V)) (i : Fin N) :
    smoothParallelFlux f R c i =ᶠ[𝓝 V] fun W => parallelFlux f R W i := by
  have hgap : 0 < c * (N : ℝ) / 2 := by positivity
  have hv : c * (N : ℝ) / 2 < weightedSpread V :=
    lt_of_lt_of_le (by linarith) (weightedSpread_lower hN hk)
  filter_upwards [(contDiff_weightedSpread hN).continuous.continuousAt.eventually
    (Ioi_mem_nhds hv)] with W hw
  have he : 1 - weightedSpread W / (c * N / 2) ≤ 0 :=
    sub_nonpos.mpr ((one_le_div hgap).mpr hw.le)
  rw [smoothParallelFlux, parallelFlux_eq f R W hN, safeSpread,
    smoothTransition.zero_of_nonpos he, add_zero]

theorem contDiffAt_parallelFlux (hN : 0 < N) (hJ : ContDiff ℝ 1 (smallMeanFlux f R))
    (hc : 0 < c) {V : Configuration N}
    (hk : c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V)) (i : Fin N) :
    ContDiffAt ℝ 1 (fun W => parallelFlux f R W i) V :=
  (contDiff_smoothParallelFlux hN hJ c i).contDiffAt.congr_of_eventuallyEq
    (smoothParallelFlux_eq f R hN hc hk i).symm

theorem particleDivergence_congr {X Y : Configuration N → Velocity} {V : Configuration N}
    (he : X =ᶠ[𝓝 V] Y) (i : Fin N) :
    particleDivergence X i V = particleDivergence Y i V := by
  refine sum_congr rfl fun k _ => ?_
  have hu : Tendsto (Function.update V i) (𝓝 (V i)) (𝓝 V) := by
    have h : HasFDerivAt (Function.update V i) (injectionAt i) (V i) :=
      hasFDerivAt_update V (V i)
    simpa [ContinuousAt] using h.continuousAt
  have he' : (fun v => X (Function.update V i v) k) =ᶠ[𝓝 (V i)]
      fun v => Y (Function.update V i v) k := by
    filter_upwards [hu.eventually he] with v hv
    exact congrArg (fun z : Velocity => z k) hv
  simp only [particleGradient, gradient, he'.fderiv_eq (𝕜 := ℝ)]

end FengWangKac
