import FengWangKac.LandauCutSpatialProducts

/-! # Smooth spatial jets for the full right-hand side on the closed time interval -/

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
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem source_smooth (R : ℝ) : ContDiff ℝ ∞ (source R) :=
  contDiff_const.mul ((bernsteinCutoff_smooth _).pow 2)

theorem Solution.spatial (hu : Solution ε R B T f u τ) : Spatial (Icc 0 τ) u :=
  ⟨fun _ => hu.smooth,hu.joint⟩

theorem Solution.matrix_spatial (hu : Solution ε R B T f u τ) (i j : Fin 3) :
    Spatial (Icc 0 τ) (fun t => matrix ε R (u t) i j) := by
  have hr := hu.radius
  have h : Spatial (Icc 0 τ) (fun t => entry ε (u t) i j) :=
    ⟨fun t ht => entry_smooth hu.core (by positivity) (hu.data t ht).support
      (hu.smooth ht).continuous i j,hu.entry_joint i j⟩
  exact (Spatial.fixed _ ((bernsteinCutoff_smooth _).pow 2)).mul h

theorem Solution.rhs_spatial (hu : Solution ε R B T f u τ) :
    Spatial (Icc 0 τ) (fun t => rhs ε R (u t)) := by
  simp_rw [rhs_eq]
  exact (Spatial.contract (A := fun t => matrix ε R (u t)) hu.matrix_spatial hu.spatial).add
    (hu.spatial.reaction (source_smooth _))

end Cut

end Landau

end FengWangKac
