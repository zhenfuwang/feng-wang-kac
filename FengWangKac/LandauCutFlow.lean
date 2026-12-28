import FengWangKac.LandauCutContraction

/-! # Stopped classical solutions of the Coulomb equation with two cutoffs -/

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

structure Solution (ε R B T : ℝ) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (τ : ℝ) : Prop where
  core : 0 < ε
  radius : 0 < R
  start : Start (2*R) B T f
  time : τ ∈ Ioc 0 T
  initial : u 0 = f
  data : ∀ t ∈ Icc 0 τ, Data (2*R) B (u t)
  joint : ∀ I : Word, ContinuousOn (fun z : ℝ × Velocity => partialD I (u z.1) z.2)
    (Icc 0 τ ×ˢ univ)
  bounds : ∀ k, ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 τ, Bounds k (u t) K
  integral : ∀ t ∈ Icc 0 τ, ∀ x, u t x = f x + ∫ r in (0:ℝ)..t, rhs ε R (u r) x
  equation : ∀ t ∈ Icc 0 τ, ∀ x,
    HasDerivWithinAt (fun r => u r x) (rhs ε R (u t) x) (Icc 0 τ) t
  hit : τ < T → ∃ x, ‖x‖ ≤ 2*R ∧ u τ x = B

theorem solve (he : 0 < ε) (hr : 0 < R) (h : Start (2*R) B T f) :
    ∃ τ u, Solution ε R B T f u τ := by
  obtain ⟨τ,u,hu⟩ := Walk.existence (model he hr) h
  have hg (s) (hs : s ∈ Icc 0 τ) := generator_eq he hr (hu.data s hs).smooth (hu.data s hs).support
  refine ⟨τ,u,he,hr,h,hu.time,hu.initial,hu.data,hu.joint,hu.bounds,?_,?_,hu.hit⟩
  · intro t ht x
    refine (hu.integral t ht x).trans (congrArg (f x + ·) ?_)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun r hr => hg r ⟨hr.1,hr.2.trans ht.2⟩ x
  intro t ht x
  rw [← hg t ht]
  exact hu.equation t ht x

theorem Solution.continuous (hu : Solution ε R B T f u τ) :
    ContinuousOn (Function.uncurry u) (Icc 0 τ ×ˢ univ) := hu.joint []

theorem Solution.smooth (hu : Solution ε R B T f u τ) (ht : t ∈ Icc 0 τ) :
    ContDiff ℝ ∞ (u t) := (hu.data t ht).smooth

theorem Solution.nonneg (hu : Solution ε R B T f u τ) (ht : t ∈ Icc 0 τ) (x : Velocity) :
    0 ≤ u t x := (hu.data t ht).nonneg x

theorem Solution.cap (hu : Solution ε R B T f u τ) (ht : t ∈ Icc 0 τ) (x : Velocity) :
    u t x ≤ B := ((hu.data t ht).range x).2

end Cut

end Landau

end FengWangKac
