import FengWangKac.LandauStageFisherVariation

/-! # Continuity of the Fisher information including both endpoints -/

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

namespace Run
variable (W : Run Z S)

theorem fisher_int (ht : t ∈ Icc 0 S) :
    Integrable (fun v => ‖logGradient (W.u t) v‖ ^ 2 * W.u t v) := by
  obtain ⟨d,hd,L,hL,_,_,hb⟩ := W.bounds
  rcases ht.1.eq_or_lt with rfl|ht'
  · exact W.density.fisher_int
  have h := hb t ⟨ht',ht.2⟩
  exact FisherVariation.integrable (h.1.fluxWeight hd hL) h.2.1

theorem fisher_continuous :
    ContinuousOn (fun s => ∫ v, ‖logGradient (W.u s) v‖ ^ 2 * W.u s v) (Icc 0 S) := by
  obtain ⟨d,hd,L,_,hpr⟩ := W.profile
  obtain ⟨G,_,hg⟩ := W.gradient
  refine continuousOn_of_dominated
    (F := fun s v => ‖logGradient (W.u s) v‖ ^ 2 * W.u s v)
    (fun _ hs => (W.fisher_int hs).aestronglyMeasurable)
    ?_ (integrable_entropyEnvelope hd (G^2) L) ?_
  · intro s hs
    have hp := hpr s hs.1
    filter_upwards [hp.upper] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp.pos v).le),
      entropyEnvelope,← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hg s hs.1 hs.2 v) 2)
      hv (hp.pos v).le (sq_nonneg _)
  · filter_upwards with v
    have hg : ContinuousOn (fun r => logGradient (W.u r) v) (Ici 0) :=
      W.score_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hr => ⟨hr,mem_univ _⟩
    exact ((hg.norm.pow 2).mul (W.time_continuous v)).mono Icc_subset_Ici_self

end Run

end Stage

end Landau

end FengWangKac
