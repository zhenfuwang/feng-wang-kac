import FengWangKac.LandauStageTransfer

/-! # A radius-independent one-sided initial trace for the normalized Hessian -/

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

theorem trace (Z : Extraction a B T f) :
    HessianRatioTrace Z.u (9*scale a+1) := by
  intro R
  let D := {z : ℝ × Velocity | 0 < z.1 →
    hessianRatio (Z.u z.1) z.2 / bracket z.2 ^ 4 ≤ 9*scale a+1}
  have he : ({0} : Set ℝ) ×ˢ closedBall (0:Velocity) R ⊆ interior D := by
    rintro ⟨t,v⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (trace_near Z v)
  obtain ⟨U,V,hU,_,h₀,hb,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) isOpen_interior he
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h₀ (mem_singleton _)))
  refine ⟨r/2,by positivity,?_⟩
  intro t ht ht' v hv
  have htU : t ∈ U := hrU (by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg ht.le]
    linarith)
  have hvV : v ∈ V := hb (by simpa only [mem_closedBall,dist_zero_right] using hv)
  have hh : (t,v) ∈ D := interior_subset (hUV (show (t,v) ∈ U ×ˢ V from ⟨htU,hvV⟩))
  exact hh ht

theorem Run.trace (W : Run Z S) : HessianRatioTrace W.u (9*scale a+1) := by
  intro R
  obtain ⟨δ,hδ,h⟩ := Stage.trace Z R
  refine ⟨min S δ,lt_min W.flow.horizon hδ,fun t ht ht' => ?_⟩
  rw [W.agree t (le_min_iff.mp ht').1]
  exact h t ht (le_min_iff.mp ht').2

end Stage

end Landau

end FengWangKac
