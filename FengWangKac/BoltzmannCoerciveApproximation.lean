import FengWangKac.BoltzmannCoerciveLocal

/-! # A quantitative five-translate approximation on each bounded velocity set -/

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

theorem diagonal_local {P Q : Offset} (hr : Rectangle P Q) (S : Offset)
    (hc : 0 < c) (hA : 0 < A) (hR : 1 ≤ R) :
    Controlled c A R (fun r f g p => diagonalGap S P Q (signal r f g) p ^ 2) := by
  have h₁ := positions_local (hr.incoming_change S) hc hA hR
  have h₂ := positions_local (hr.outgoing_change S) hc hA hR
  have hs : 0 < surface.real univ := by rw [surface_mass]; positivity
  apply h₁.combine h₂ (div_pos (by norm_num : (0:ℝ) < 2) hs)
  intro C a r f g d p
  rw [div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm _ (surface.real _)]
  exact diagonal_mean hr S d p

theorem five_local (hc : 0 < c) (hA : 0 < A) (hR : 1 ≤ R) :
    Controlled c A R
      (fun r f g p => (signal r f g p.1 - five (signal r f g) p)^2) := by
  have h₁ := diagonal_local rectangle_one 0 hc hA hR
  have h₂ := diagonal_local rectangle_two twist hc hA hR
  exact h₁.combine h₂ (by norm_num : (0:ℝ) < 2) fun _ p => five_control _ p

end HardRelaxation

end FengWangKac.Boltzmann
