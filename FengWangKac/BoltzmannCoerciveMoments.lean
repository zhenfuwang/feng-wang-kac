import FengWangKac.BoltzmannCoerciveTests

/-! # Moment matching annihilates every polynomial collision invariant -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem Trial.base_law (d : Trial c C a A g f r) : PositiveDensity g :=
  ⟨d.base.pos,d.moments.mass.symm.trans d.law.mass⟩

theorem Trial.orthogonal (d : Trial c C a A g f r)
    (x : ℝ) (z : Velocity) (y : ℝ) :
    Integrable (fun v => current r f g v * Relaxation.polynomial x z y v) ∧
    (∫ v, current r f g v * Relaxation.polynomial x z y v) = 0 := by
  have hp := Relaxation.polynomial_test x z y
  have h₁ := test_int d.bounds d.meas hp
  have h₂ := test_int d.base d.base_meas hp
  have he : (fun v => current r f g v * Relaxation.polynomial x z y v) =
      fun v => r * (Relaxation.polynomial x z y v * f v - Relaxation.polynomial x z y v * g v) := by
    funext v
    unfold current
    ring
  rw [he]
  refine ⟨(h₁.sub' h₂).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub h₁ h₂,polynomial_integral d.bounds d.law d.meas,
    polynomial_integral d.base d.base_law d.base_meas,d.moments.momentum,d.moments.energy,
    sub_self,mul_zero]

end HardRelaxation

end FengWangKac.Boltzmann
