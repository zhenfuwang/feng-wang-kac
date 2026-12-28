import FengWangKac.LandauCutFamilyUniform
import FengWangKac.LandauWalkSpatialLimit

/-! # All spatial jets along moving positive times -/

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

namespace Family
variable {F : Family a B T f} {times : ℕ → ℝ}

theorem controlled (F : Family a B T f)
    (h : ∀ n, times n ∈ Icc 0 (F.stop n)) (hδ : 0 < δ)
    (ht : ∀ᶠ n in atTop, δ ≤ times n) :
    Controlled (fun n => F.flow n (times n)) where
  regular n := (F.solves n).smooth (h n)
  bounds k x := by
    obtain ⟨K,hK,hk⟩ := F.local_decay k (by decide : 3 ≤ 3) hδ
    refine ⟨K,hK,?_⟩
    filter_upwards [ht,hk (1+‖x‖) (le_add_of_nonneg_right (norm_nonneg _))] with n hn hi
    intro I hI y hy
    have hy' : ‖y‖ ≤ 1+‖x‖ := by
      rw [mem_closedBall,dist_eq_norm] at hy
      exact (norm_le_norm_sub_add y x).trans (by linarith)
    exact (hi (times n) ⟨hn,(h n).2⟩ I hI y hy').trans
      (mul_le_of_le_one_right hK.le (weight_one _ _))

theorem controlled_of_limit (F : Family a B T f)
    (h : ∀ n, times n ∈ Icc 0 (F.stop n)) (ht : 0 < t) (hl : Tendsto times atTop (𝓝 t)) :
    Controlled (fun n => F.flow n (times n)) :=
  F.controlled h (half_pos ht) (hl.eventually (le_mem_nhds (half_lt_self ht)))

end Family

end Cut

end Landau

end FengWangKac
