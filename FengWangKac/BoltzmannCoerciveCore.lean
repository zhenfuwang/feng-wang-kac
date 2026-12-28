import FengWangKac.BoltzmannCoerciveTruncation

/-! # Integrating the local entropy comparison with exact moment cancellation -/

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

theorem Converges.core_le (d : Converges c C a A g seq scale h)
    (hR : 1 ≤ R) (n : ℕ) :
    scale n ^ 2 * core R (seq n) g ≤ 1/8 +
      2*C * (∫ v, localError R (logs g seq scale n) h v) + 2 * ∫ v, outer C a R h v := by
  have ht := d.trial n
  obtain ⟨hi,he⟩ := d.orthogonal n
  have h₁ := (ht.entropy_int.const_mul (scale n ^ 2)).const_mul (1/8)
  have h₂ := (d.error_int hR n).const_mul (2*C)
  have h₃ := (d.outer_int R).const_mul 2
  have hs := integral_mono ((ht.entropy_int.indicator measurableSet_ball).const_mul (scale n ^ 2))
    (((hi.add'' h₁).add'' h₂).add'' h₃) (ht.truncated h R)
  rw [integral_const_mul,integral_indicator measurableSet_ball,
    integral_add ((hi.add'' h₁).add'' h₂) h₃,integral_add (hi.add'' h₁) h₂,integral_add hi h₁,
    he,zero_add,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at hs
  simpa only [core,logs,show scale n ^ 2 * (∫ v, density (seq n) g v) = 1 from ht.unit,mul_one]
    using hs

end HardRelaxation

end FengWangKac.Boltzmann
