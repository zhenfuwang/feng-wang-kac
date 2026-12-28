import FengWangKac.LandauReference

/-! # Restriction of complete Landau flows to pre-stopping trajectories -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Complete
open Cut Stage
variable (hu : Complete u) (hi : Admissible a (u 0))
include hu hi

/-- On every closed finite interval the complete solution agrees with an
approximation limit with strictly more time remaining. -/
theorem run (hT : 0 < T) :
    ∃ (B : ℝ) (Z : Extraction a B (T+1) (u 0)) (W : Run Z T), EqOn u W.u (Icc 0 T) := by
  have hT' : 0 < T+1 := by positivity
  obtain ⟨B,hB,h⟩ := no_early_stop a (u 0) hT'
  obtain ⟨Z⟩ := Cut.extract hi hB hT'
  obtain ⟨W⟩ := Stage.restrict Z hT (by rw [h Z];exact lt_add_one _)
  obtain ⟨_,hp⟩ := hu _ Z.positive
  have he := hp.unique Z.piece Z.initial.symm
  refine ⟨B,Z,W,fun t ht => (he ?_).trans (W.agree t ht.2).symm⟩
  rw [h Z]
  exact ⟨ht.1,ht.2.trans (lt_add_one _).le⟩

theorem conservation (ht : 0 ≤ t) :
    (∫ v, u t v) = 1 ∧ (∫ v, u t v • v) = 0 ∧ (∫ v, ‖v‖^2 * u t v) = 3 := by
  obtain ⟨_,_,W,h⟩ := hu.run hi (show 0 < t+1 by positivity)
  have hs : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
  rw [h hs]
  exact ⟨W.mass t ht,W.momentum hs,W.energy hs⟩

theorem information (ht : 0 ≤ t) :
    Integrable (fun v => ‖logGradient (u t) v‖ ^ 2 * u t v) ∧
    (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ a.I₀ ∧
    velocityEntropy (u t) maxwellian ≤ a.H₀ + log maxwellianScale + 3/2 := by
  obtain ⟨_,_,W,h⟩ := hu.run hi (show 0 < t+1 by positivity)
  have hs : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
  rw [h hs]
  exact ⟨W.fisher_int hs,W.fisher hs,W.entropy hs⟩

theorem reference : Reference (u 0) u := by
  refine ⟨rfl,hu.trajectory,hu.smooth,fun _ ht => (hu.conservation hi ht).1,?_⟩
  exact .of_bound (I := a.I₀) fun t ht =>
    ⟨(hu.information hi ht.le).1,(hu.information hi ht.le).2.1⟩

end Complete

end Landau

end FengWangKac
