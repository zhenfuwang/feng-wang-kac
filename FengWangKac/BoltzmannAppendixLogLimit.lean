import FengWangKac.BoltzmannAppendixContinuation
import FengWangKac.SharpSobolevTaylor

/-! # Closure of the logarithmic derivative estimates under pointwise convergence -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

open InnerProductSpace

theorem local_remainder (h : LogControl f L) (v : Velocity) (hx : ‖ξ‖ ≤ 1) :
    |logDensity f (v+ξ) - logDensity f v - fderiv ℝ (logDensity f) v ξ| ≤
      L*(2*bracket v)^2 * ‖ξ‖^2 := by
  have hl := pow_le_pow_left₀ (bracket_pos _).le (local_bracket hx v) 2
  have hm := pow_le_pow_left₀ (bracket_pos v).le
    (show bracket v ≤ 2*bracket v by linarith [bracket_pos v]) 2
  rw [bracket_sq] at hl hm
  have he := h.remainder ((linearEnergy_one v).trans hm) (v := v+ξ) hl (w := v) hm
  rw [add_sub_cancel_left] at he
  exact he

theorem score_cluster (hs : ∀ n, LogControl (seq n) L)
    (hh : ∀ v, Tendsto (fun n => logDensity (seq n) v) atTop (𝓝 (logDensity f v)))
    (hφ : Tendsto φ atTop atTop)
    (hp : Tendsto (fun n => fderiv ℝ (logDensity (seq (φ n))) v) atTop (𝓝 P)) :
    HasFDerivAt (logDensity f) P v := by
  let p := (toDual ℝ Velocity).symm P
  have he : toDual ℝ Velocity p = P := (toDual ℝ Velocity).apply_symm_apply P
  rw [← he]
  apply Sobolev.derivative_of_remainder (B := L*(2*bracket v)^2)
  intro ξ hx
  have ht : Tendsto (fun n => fderiv ℝ (logDensity (seq (φ n))) v ξ)
      atTop (𝓝 ⟪p,ξ⟫_ℝ) := by
    rw [show ⟪p,ξ⟫_ℝ = toDual ℝ Velocity p ξ from rfl,he]
    have hc : Continuous (fun Q : Velocity →L[ℝ] ℝ => Q ξ) :=
      continuous_id.clm_apply continuous_const
    exact (hc.tendsto _).comp hp
  exact le_of_tendsto ((((hh (v+ξ)).comp hφ).sub ((hh v).comp hφ)).sub ht).abs
    (Eventually.of_forall fun n => local_remainder (hs (φ n)) v hx)

theorem score_extract (hs : ∀ n, LogControl (seq n) L)
    (hh : ∀ v, Tendsto (fun n => logDensity (seq n) v) atTop (𝓝 (logDensity f v)))
    (v : Velocity) (hφ : Tendsto φ atTop atTop) :
    ∃ P, HasFDerivAt (logDensity f) P v ∧ ∃ ι : ℕ → ℕ,
      Tendsto (fun n => fderiv ℝ (logDensity (seq (φ (ι n)))) v) atTop (𝓝 P) := by
  let X := fun n => fderiv ℝ (logDensity (seq (φ n))) v
  have hx (n) : X n ∈ Metric.closedBall 0 (L * bracket v) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hs _).first _
  obtain ⟨P,_,ι,hι,hP⟩ := (isCompact_closedBall _ _).tendsto_subseq hx
  exact ⟨P,score_cluster hs hh (hφ.comp hι.tendsto_atTop) hP,ι,hP⟩

theorem score_limit (hs : ∀ n, LogControl (seq n) L)
    (hh : ∀ v, Tendsto (fun n => logDensity (seq n) v) atTop (𝓝 (logDensity f v)))
    (v : Velocity) :
    Tendsto (fun n => fderiv ℝ (logDensity (seq n)) v) atTop
      (𝓝 (fderiv ℝ (logDensity f) v)) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨P,hP,ι,hi⟩ := score_extract hs hh v hφ
  rw [hP.fderiv]
  exact ⟨ι,hi⟩

theorem control_limit (hs : ∀ n, LogControl (seq n) L)
    (hh : ∀ v, Tendsto (fun n => logDensity (seq n) v) atTop (𝓝 (logDensity f v))) :
    LogControl f L := by
  have hd := score_limit hs hh
  refine ⟨(hs 0).nonneg,fun v => ?_,fun v => ?_,fun R hR v hv w hw => ?_⟩
  · obtain ⟨_,hp,_⟩ := score_extract hs hh v tendsto_id
    exact hp.differentiableAt
  · exact le_of_tendsto (hd v).norm (Eventually.of_forall fun n => (hs n).first v)
  exact le_of_tendsto ((hd v).sub (hd w)).norm
    (Eventually.of_forall fun n => (hs n).variation R hR v hv w hw)

end Appendix

end FengWangKac.Boltzmann
