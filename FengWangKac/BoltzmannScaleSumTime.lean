import FengWangKac.BoltzmannScaleSumPeak

/-! # Unconditional time integrability summed over every dyadic scale -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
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

def integralAt (u : ℝ → Velocity → ℝ) (α j s t : ℝ) (i : ℕ) :=
  ∫ y in s..t, Accumulated.charge u α j i y

theorem integralAt_nn (hl : S.Limit φ u) (hj : 0 < j) (hst : s ≤ t) (i : ℕ) :
    0 ≤ integralAt u α j s t i :=
  intervalIntegral.integral_nonneg hst fun _ _ => charge_nn hl hj _ _

/-- The velocity center can depend on time and scale. The constant works
across arbitrary time intervals, including singular times. -/
theorem time (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hj : 0 < j) :
    ∃ C > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t → ∀ n : ℕ,
      ∑ i ∈ Finset.range n, integralAt u (-(2+ν₀)) j s t i ≤ C*(1+(t-s)) := by
  obtain ⟨C,hC,h⟩ := integrated hl hb hu hj
  refine ⟨C,hC,fun s t hs hst n => ?_⟩
  unfold integralAt
  rw [← intervalIntegral.integral_finset_sum (f := Accumulated.charge u (-(2+ν₀)) j)
    (fun i _ => (charge_cont hl hj i).intervalIntegrable _ _),intervalIntegral.integral_of_le hst]
  exact (h s t hs hst n).le

theorem summable (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hj : 0 < j) (hs : 0 ≤ s) (hst : s ≤ t) :
    Summable (integralAt u (-(2+ν₀)) j s t) := by
  obtain ⟨C,_,h⟩ := time hl hb hu hj
  exact summable_of_sum_range_le (integralAt_nn hl hj hst) (h s t hs hst)

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
