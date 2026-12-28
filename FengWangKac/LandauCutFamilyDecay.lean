import FengWangKac.LandauCutPrepared

/-! # Uniform estimates along a sequence of regularization scales -/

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

theorem size_pos (F : Family a B T f) : 0 < B := a.gaussian_pos.trans F.level

theorem core_limit (F : Family a B T f) :
    Tendsto (fun n => SmoothProfile.radius (F.index n)) atTop (𝓝 0) :=
  SmoothProfile.radius_limit.comp F.mono.tendsto_atTop

theorem grows (F : Family a B T f) :
    Tendsto (fun n => extent (F.index n)) atTop atTop :=
  extent_limit.comp F.mono.tendsto_atTop

theorem begins (F : Family a B T f) (x : Velocity) :
    Tendsto (fun n => F.flow n 0 x) atTop (𝓝 (f x)) := by
  simp_rw [(F.solves _).initial]
  exact (initial_limit F.density x).comp F.mono.tendsto_atTop

theorem decay (F : Family a B T f) (hm : 3 ≤ m₀) :
    ∃ K > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (F.stop n), Decay 2 m₀ K (F.flow n t) := by
  obtain ⟨A,ha,h⟩ := initial_decay F.density m₀
  have := a.gradient_pos
  obtain ⟨r,_,K,hK,hk⟩ := propagation 2 hm F.size_pos F.time ha
    (lowerMass_pos a) (by positivity : 0 < 4*a.L₁)
  refine ⟨K,hK,?_⟩
  filter_upwards [F.grows.eventually (eventually_ge_atTop r)] with n hn
  exact hk (F.solves n) (SmoothProfile.radius_le _) hn (h _) (initial_lower F.density _)

theorem local_decay (F : Family a B T f) (k : ℕ) (hm : 3 ≤ m₀) (hδ : 0 < δ) :
    ∃ K > (0:ℝ), ∀ r ≥ (1:ℝ), ∀ᶠ n in atTop,
      ∀ t ∈ Icc δ (F.stop n), LocalDecay r k m₀ K (F.flow n t) := by
  obtain ⟨A,ha,h⟩ := initial_decay F.density (m₀+k)
  have := a.gradient_pos
  obtain ⟨R,_,K,hK,hk⟩ := smoothing k hm F.size_pos F.time ha
    (lowerMass_pos a) (by positivity : 0 < 4*a.L₁) hδ
  refine ⟨K,hK,fun r hr => ?_⟩
  filter_upwards [F.grows.eventually (eventually_ge_atTop R),
    F.grows.eventually (eventually_ge_atTop (8^k*r))] with n hn hn'
  have hi := (h (F.index n)).weaken (by decide : 1 ≤ 2) le_rfl
  exact fun t ht => (hk (F.solves n) (SmoothProfile.radius_le _) hn hr hn' hi
    (initial_lower F.density _) t ht).weaken hK le_rfl (Nat.le_succ _) le_rfl

end Family

end Cut

end Landau

end FengWangKac
