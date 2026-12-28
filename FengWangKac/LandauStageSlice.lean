import FengWangKac.LandauStageClock

/-! # Finite-time dynamics on an auxiliary smooth path -/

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

/-- Only the equation is restricted to the observation interval.
Smooth continuation past the endpoint simplifies differentiation. -/
structure Flow (S : ℝ) (u : ℝ → Velocity → ℝ) (σ : ℝ → Velocity → DiffusionFrame) : Prop where
  horizon : 0 < S
  pos : ∀ t, 0 ≤ t → ∀ x, 0 < u t x
  continuous : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ)
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  coeff_integrable : ∀ t, 0 < t → ∀ x, HasLandauCoefficient (u t) x
  factor : ∀ t, 0 < t → ∀ x p, frameQuadratic (σ t x) p = landauQuadratic (u t) x p
  equation : ∀ t, 0 < t → t ≤ S → ∀ x,
    deriv (fun s => u s x) t = frameLaplacian (σ t x) (u t) x + 8 * π * u t x ^ 2

namespace Flow
variable (H : Flow S u σ)
include H

theorem nonneg (t : ℝ) (ht : 0 ≤ t) (x : Velocity) : 0 ≤ u t x := (H.pos t ht x).le

theorem slice (t : ℝ) (ht : 0 ≤ t) : Continuous (u t) :=
  H.continuous.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht,mem_univ _⟩

theorem regular (t : ℝ) (ht : 0 < t) : ContDiff ℝ ∞ (u t) := smooth_space H.smooth ht

theorem space (t : ℝ) (ht : 0 < t) : ContDiff ℝ (1+1) (u t) := c2 (H.regular t ht)

theorem time (t : ℝ) (ht : 0 < t) (x : Velocity) :
    DifferentiableAt ℝ (fun s => u s x) t :=
  ((smooth_at H.smooth ht x).differentiableAt (by simp)).comp (f := fun s : ℝ => (s,x)) t
    (differentiableAt_id.prodMk (differentiableAt_const _))

end Flow

structure Run (Z : Extraction a B T f) (S : ℝ) where
  u : ℝ → Velocity → ℝ
  σ : ℝ → Velocity → DiffusionFrame
  flow : Flow S u σ
  interior : S < Z.τ
  agree : ∀ t, t ≤ S → u t = Z.u t
  values : ∀ t, 0 ≤ t → ∃ s ∈ Ico 0 Z.τ, u t = Z.u s
  positive : ∀ t, 0 < t → ∃ s ∈ Ioo 0 Z.τ, u t = Z.u s

end Stage

end Landau

end FengWangKac
