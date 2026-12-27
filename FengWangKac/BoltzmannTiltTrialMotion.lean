import FengWangKac.BoltzmannTiltSymmetricDifference
import FengWangKac.BoltzmannTiltMixedBound

/-! # Finite-difference bounds for every incidence pattern in the trial law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

theorem Differences.ordered (h : Differences Q M D) (hm : M ≤ C) (hd : 2*D ≤ C)
    (p : Pair) (σ : Direction) (hs : ‖shift p σ‖ ≤ 1) :
    Varies (C*min (Boltzmann.speed p) 1*‖shift p σ‖)
      (Q p+Q p.swap) (Q (outgoing p σ)+Q (outgoing p σ).swap) := by
  have hp := add_nonneg (h.positive p) (h.positive p.swap)
  rcases le_total (Boltzmann.speed p) 1 with hr | hr
  · rw [min_eq_left hr]
    exact (h.short p σ hs hr).mono hp (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (speed_nonneg _)) (norm_nonneg _))
  rw [min_eq_right hr,mul_one]
  exact (h.long p σ hs).mono hp (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

def motionPrice (M D : ℝ) := M + 2*D + firstProduct M + 2*mixedProduct M D

theorem motionPrice_nonneg (hm : 0 ≤ M) (hd : 0 ≤ D) : 0 ≤ motionPrice M D := by
  unfold motionPrice firstProduct mixedProduct
  positivity

theorem Differences.motion (h : Differences Q M D) : SmallMotion Q (motionPrice M D) := by
  have hm := h.first_nonneg
  have hd := h.mixed_nonneg
  have hp : 0 ≤ firstProduct M := by unfold firstProduct; positivity
  have hq : 0 ≤ mixedProduct M D := by unfold mixedProduct; positivity
  have h₁ : M ≤ motionPrice M D := by unfold motionPrice; linarith
  have h₂ : 2*D ≤ motionPrice M D := by unfold motionPrice; linarith
  have h₃ : firstProduct M ≤ motionPrice M D := by unfold motionPrice; linarith
  have h₄ : 2*mixedProduct M D ≤ motionPrice M D := by unfold motionPrice; linarith
  intro p σ hs
  exact ⟨h.ordered h₁ h₂ p σ hs,fun v => (h.left v).ordered h₁ h₂ p σ hs,
    fun v w => ((h.left v).mul (h.right w)).ordered h₃ h₄ p σ hs⟩

theorem price_inverse (hm : 0 ≤ M) (hd : δ ∈ Ioc (0:ℝ) 1) (D : ℝ) :
    motionPrice M (D*δ⁻¹) ≤ motionPrice M D * δ⁻¹ := by
  have he := one_le_inv₀ hd.1 |>.mpr hd.2
  have hp : 0 ≤ M+firstProduct M+4*M^2*(1+2*M) := by unfold firstProduct; positivity
  have hh := le_mul_of_one_le_right hp he
  unfold motionPrice mixedProduct
  linarith only [hh]

theorem trial_motion (hf : PositiveDensity f) (h : Spatial P K)
    (hp : ∀ p, 1/2 ≤ P p) (hc : TestBound kernelPair C) (hd : δ ∈ Ioc (0:ℝ) 1) :
    SmallMotion (roundPair f P δ)
      (motionPrice (firstFactor K) (mixedFactor K C*δ⁻¹)) :=
  (round_differences hf h hp hc hd).motion

end Tilt

end Matching

end FengWangKac.Boltzmann
