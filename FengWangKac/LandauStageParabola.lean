import FengWangKac.LandauStageProfile
import FengWangKac.InitialBarrier

/-! # Quadratic comparison at an arbitrary velocity -/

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

/-- The spatial coefficient can depend on the chosen centre. -/
def parabola (x : Velocity) (A M C t : ℝ) (y : Velocity) :=
  M * ‖y-x‖^2 + (C*t+A)

theorem parabola_space (x : Velocity) (A M C t : ℝ) :
    ContDiff ℝ (1+1) (parabola x A M C t) :=
  (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add contDiff_const

theorem parabola_time (x : Velocity) (A M C t : ℝ) (y : Velocity) :
    HasDerivAt (fun r => parabola x A M C r y) C t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul C).add_const A).const_add (M*‖y-x‖^2)

theorem parabola_trace (x : Velocity) (A M C t : ℝ) (S : DiffusionFrame) (y : Velocity) :
    frameLaplacian S (parabola x A M C t) y = M*(2*frameTrace S) := by
  have hc : ContDiff ℝ (1+1) (fun v : Velocity => ‖v-x‖^2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have he := InitialBarrier.lap_radius S x y 0
  simp only [add_zero] at he
  unfold parabola
  rw [laplacian_add (contDiff_const.mul hc) contDiff_const,laplacian_scale hc,he]
  simp [frameLaplacian,directionalSecond]

theorem growth_contact (hg : Growth n K L f y X) (hf : ContDiff ℝ ∞ f)
    (hk : 0 < K) (hl : 0 < L) (hm : 0 < M) (hb : f y ≤ B)
    (hv : ∀ z, f z - parabola x A M C t z ≤ f y - parabola x A M C t y) :
    X ≤ M*(2*L) + K*(B+1) := by
  obtain ⟨S,α,hS,hα,he⟩ := hg
  have hq := frameLaplacian_le_at_max (c2 hf) (parabola_space _ _ _ _ _) hv S
  rw [parabola_trace] at hq
  refine he.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add hb (weight_one _ _)) hk.le))
  exact (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hS (by norm_num)) hm.le)) hα.1).trans
      (mul_le_of_le_one_left (by positivity) hα.2)

end Stage

end Landau

end FengWangKac
