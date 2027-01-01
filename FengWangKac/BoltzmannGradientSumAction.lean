import FengWangKac.BoltzmannGradientSumIntegrated

/-! # Uniform control of the discounted comparison actions on every time interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace GradientSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Comparison Comparison.GradientChaos
open Sharp.Sobolev hiding radius_pos
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}
variable {G : Velocity → Velocity} {z : ℝ}

theorem bound (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ C > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t → ∀ n : ℕ,
      (∑ i ∈ Finset.range n,
        dy i^(-2-γ-ν₀) * Delayed.action b γ u s t (dy i)) ≤ C*(1+(t-s)) := by
  obtain ⟨B,hB,h⟩ := integrated hl hb hc
  have hz : 0 ≤ GradientChaos.factor b := mul_nonneg (by norm_num) S.base.nonneg
  refine ⟨(1+GradientChaos.factor b)*B,by positivity,fun s t hs hst n => ?_⟩
  have h₀ := (h s t hs hst n).le
  unfold prices at h₀
  rw [integral_finset_sum _ (fun i _ => (GradientChaos.price_int hl hs
    (radius_pos i) t).const_mul _)] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h₀ hz
  rw [Finset.mul_sum] at h₁
  have hi := sub_nonneg.mpr hst
  refine le_trans ?_ (h₁.trans ?_)
  · exact Finset.sum_le_sum fun i _ => by
      rw [integral_const_mul,Delayed.action,mul_left_comm]
  rw [mul_assoc (1+_)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- This estimate includes intervals that cross singular times. -/
theorem summable (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 ≤ s) (ht : s ≤ t) :
    Summable (fun i => dy i^(-2-γ-ν₀) * Delayed.action b γ u s t (dy i)) := by
  obtain ⟨C,_,h⟩ := bound hl hb hc
  exact summable_of_sum_range_le (fun i => mul_nonneg
    (Real.rpow_nonneg (radius_pos i).le _) (Delayed.action_nn hl hs t (radius_pos i)))
    (h s t hs ht)

end GradientSum
end FengWangKac.Boltzmann.Continuation.Viscosity
