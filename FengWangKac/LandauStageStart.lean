import FengWangKac.LandauStageMollifier

/-! # Relative initial energy bound for the regularizing sequence -/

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

open SmoothProfile

def scale (a : InitialBounds) := 9*(derivativeMass * 2 * (a.L₂+a.L₁^2))^2

theorem scale_nonneg (a : InitialBounds) : 0 ≤ scale a := by unfold scale; positivity

theorem initial_energy (F : Family a B T f) (x : Velocity) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ y, ‖y-x‖ ≤ r →
      orderedSquare 2 (F.flow n 0) y ≤ scale a * (bracket x^4 * f x^2) := by
  obtain ⟨r,hr,h⟩ := curvature_local F.density x
  refine ⟨r,hr,?_⟩
  filter_upwards [F.core_limit.eventually (gt_mem_nhds hr),
    F.grows.eventually (eventually_gt_atTop (r+‖x‖))] with n hn hn'
  intro y hy
  have he : ‖y‖ < extent (F.index n) := by linarith only [hn',hy,norm_sub_norm_le y x]
  rw [(F.solves n).initial,square_germ (cutoff_germ he) 2]
  refine (square_curvature (average_smooth F.density.continuous _)
    (average_curvature F.density hn.le (h y hy))).trans_eq ?_
  unfold curvature scale
  ring

end Stage

end Landau

end FengWangKac
