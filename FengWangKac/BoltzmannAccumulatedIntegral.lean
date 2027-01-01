import FengWangKac.BoltzmannAccumulatedSum

/-! # The cumulative cost of the nested intervals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}
open MassTime (radius_pos radius_one twice)

local notation "dy" => MassTime.radius

def start (ν₀ T H : ℝ) (i : ℕ) := max 0 (T-H*dy i^ν₀)

theorem start_mem (hT : 0 ≤ T) (hH : 0 < H) (ν₀ : ℝ) (i : ℕ) :
    start ν₀ T H i ∈ Icc (0:ℝ) T :=
  ⟨le_max_left _ _,max_le hT (sub_le_self _ (mul_pos hH
    (Real.rpow_pos_of_pos (radius_pos _) _)).le)⟩

def cost (u : ℝ → Velocity → ℝ) (γ j ν₀ T H : ℝ) (i : ℕ) :=
  ∫ t in start ν₀ T H i..T, charge u γ j i t

def total (u : ℝ → Velocity → ℝ) (γ j ν₀ T H : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, cost u γ j ν₀ T H i

theorem before (hT : 0 ≤ T) (hH : 0 < H) (i : ℕ) :
    (∫ t in (0:ℝ)..start ν₀ T (2*H) i, single u γ j ν₀ T H i t) = 0 := by
  by_cases he : T-2*H*dy i^ν₀ ≤ 0
  · rw [start,max_eq_left he,intervalIntegral.integral_same]
  have hz : EqOn (single u γ j ν₀ T H i) (fun _ => (0:ℝ))
      (uIcc 0 (start ν₀ T (2*H) i)) := by
    rw [uIcc_of_le (start_mem hT (by positivity : 0 < 2*H) ν₀ i).1,
      start,max_eq_right (not_le.mp he).le]
    intro t ht
    rw [single,ramp_zero (mul_pos hH (Real.rpow_pos_of_pos (radius_pos _) _))
      (by rw [← mul_assoc]; exact ht.2),mul_zero]
  rw [intervalIntegral.integral_congr hz,intervalIntegral.integral_zero]

theorem integral_single (hl : S.Limit φ u) (hj : 0 < j) (hT : 0 ≤ T) (hH : 0 < H)
    (i : ℕ) :
    (∫ t in (0:ℝ)..T, single u γ j ν₀ T H i t) ≤ cost u γ j ν₀ T (2*H) i := by
  have hi := (single_cont (ν₀ := ν₀) (T := T) (H := H) hl hj i).intervalIntegrable
    (μ := volume)
  let a := start ν₀ T (2*H) i
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a T),
    before hT hH,zero_add]
  refine intervalIntegral.integral_mono_on (start_mem hT (by positivity : 0 < 2*H) ν₀ i).2
    (hi a T) ((charge_cont hl hj i).intervalIntegrable a T) ?_
  intro t _
  exact mul_le_of_le_one_right (charge_nn hl hj i t) (ramp_mem _ _ _).2

theorem integral_major (hl : S.Limit φ u) (hj : 0 < j) (hT : 0 ≤ T) (hH : 0 < H)
    (n : ℕ) :
    (∫ t in (0:ℝ)..T, major u γ j ν₀ T H n t) ≤
      T+2^(-γ)*total u γ j ν₀ T (2*H) n := by
  have hs : Continuous (fun t => ∑ i ∈ Finset.range n, single u γ j ν₀ T H i t) :=
    continuous_finset_sum _ fun i _ => single_cont hl hj i
  unfold major total
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuous_const.mul hs).intervalIntegrable _ _),intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,mul_one,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum (f := single u γ j ν₀ T H)
      (fun i _ => (single_cont hl hj i).intervalIntegrable _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => integral_single hl hj hT hH i) (by positivity))

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
