import FengWangKac.BoltzmannCoerciveLarge
import FengWangKac.BoltzmannCoerciveSmall

/-! # A nonlinear entropy comparison for one collision with a slow partner -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

/-- Entries with index one are values of the comparison density. The only
identity required of them is the multiplicative collision invariant. -/
theorem scalar (hx : 0 < x) (hy : 0 < y)
    (hu : c ≤ u₀) (hu' : c ≤ u₁) (hv : Small B δ ρ v₀ v₁) (hw : Small B δ ρ w₀ w₁)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hδ' : 4*δ ≤ 1) (hr : 0 ≤ ρ) (hB : distance x y ≤ B)
    (he : y*u₁ = v₁*w₁) (hm : max x y ≤ ρ) :
    c*δ^2*contrast x y ≤ 2*exp 2*contrast (x*u₀) (v₀*w₀) +
      2*ρ*(contrast u₀ u₁ + contrast v₀ v₁ + contrast w₀ w₁) := by
  have h₁ := hc.trans_le hu
  have h₂ := hc.trans_le hu'
  have ha := mul_nonneg (show 0 ≤ 2*exp 2 by positivity)
    (contrast_nonneg (mul_pos hx h₁) (mul_pos hv.left hw.left))
  have hb := mul_nonneg (show 0 ≤ 2*ρ by positivity) (contrast_nonneg h₁ h₂)
  have hd := mul_nonneg (show 0 ≤ 2*ρ by positivity) (contrast_nonneg hv.left hv.right)
  have hf := mul_nonneg (show 0 ≤ 2*ρ by positivity) (contrast_nonneg hw.left hw.right)
  rcases le_or_gt (δ*distance x y) (distance (x*u₀) (v₀*w₀)) with h|h
  · rcases large_change hx hy hu hu' hv hw hc hδ (by linarith) hr hB he h with H|H|H <;>
      linarith only [ha,hb,hd,hf,H]
  rcases small_change hx hy hu hu' hv hw hc hδ hδ' hr hB he hm h with H|H|H <;>
    linarith only [ha,hb,hd,hf,H]

end HardRelaxation

end FengWangKac.Boltzmann
