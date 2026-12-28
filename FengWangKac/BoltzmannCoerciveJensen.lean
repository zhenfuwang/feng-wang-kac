import FengWangKac.BoltzmannCoerciveTent

/-! # A mean square bound requiring only a pointwise majorant -/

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

theorem average_square {b : Velocity → ℝ} (hb : Integrable b)
    (hi : Integrable (fun z => tent z * h z))
    (he : ∀ z, tent z * (h z)^2 ≤ b z) :
    (∫ z, tent z * h z)^2 ≤ mass * ∫ z, b z := by
  let m := ∫ z, tent z * h z
  have hm := mass_pos
  let N := mass
  have hn : 0 < N := hm
  have hp (z : Velocity) :
      2*(N*m)*(tent z * h z) ≤ m^2 * tent z + N^2 * b z := by
    have h₀ := mul_nonneg (tent_nonneg z) (sq_nonneg (m - N*h z))
    linarith only [h₀,mul_le_mul_of_nonneg_left (he z) (sq_nonneg N)]
  have h₁ := integral_mono (hi.const_mul (2*(N*m)))
    ((tent_int.const_mul (m^2)).add (hb.const_mul (N^2))) hp
  simp only [Pi.add_apply] at h₁
  rw [integral_const_mul,integral_add (tent_int.const_mul _) (hb.const_mul _),
    integral_const_mul,integral_const_mul] at h₁
  change 2*(N*m)*m ≤ m^2 * N + N^2 * ∫ z, b z at h₁
  change m^2 ≤ N * ∫ z, b z
  apply le_of_mul_le_mul_left _ hn
  linarith only [h₁]

end HardRelaxation

end FengWangKac.Boltzmann
