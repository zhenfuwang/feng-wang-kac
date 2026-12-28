import FengWangKac.BoltzmannSphereChange

/-! # Quadratic weak formulation for the normalized hard sphere kernel -/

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
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem flux_tested (hf : TwoGaussians f c C a A) (hm : Measurable f)
    (h : QuadraticTest ψ K) :
    (∫ v, ψ v * Q sphereRate f f v) = (4*π)⁻¹ * ∫ e, tested f ψ e ∂events := by
  have hi := tested_int hf hm h
  rw [integral_prod _ hi,Measure.volume_eq_prod,integral_prod _ hi.integral_prod_left,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [Q_eq,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [sphereRate,hardSphere_rate,tested,flux,before,after,product,div_eq_mul_inv]
  ring

theorem weak (hf : TwoGaussians f c C a A) (hm : Measurable f) (h : QuadraticTest ψ K) :
    (∫ v, ψ v * Q sphereRate f f v) =
      -(16*π)⁻¹ * ∫ e, collisionChange ψ e * flux f e ∂events := by
  rw [flux_tested hf hm h,flux_change hf hm h]
  field_simp
  ring

theorem weak_invariant (hf : TwoGaussians f c C a A) (hm : Measurable f)
    (h : QuadraticTest ψ K) (he : ∀ e, collisionChange ψ e = 0) :
    (∫ v, ψ v * Q sphereRate f f v) = 0 := by
  rw [weak hf hm h]
  simp [he]

end HardRelaxation

end FengWangKac.Boltzmann
