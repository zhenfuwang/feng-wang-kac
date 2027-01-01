import FengWangKac.BoltzmannTimeContentFine

/-! # A logarithmic improvement at the critical Hausdorff exponent -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal Topology

namespace FengWangKac.Boltzmann.Continuation.Viscosity
namespace TimeContent

variable {E : Set ℝ} {P R W : ℕ → ℝ} {a b x y s t r d ε : ℝ}
variable {F : Finset (ℕ × ℝ)} {n i : ℕ}

open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Partial
open MassTime (radius_pos)
local notation "dy" => MassTime.radius
variable {γ ν₀ l D H C A L Λ : ℝ} {β : ℝ → ℝ} {b₀ : Angular}
variable {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {φ : ℕ → ℕ} {S : Scheme b₀ γ f}

/-- These covers allow different interval lengths in the same cover.
The exponent is meaningful up to and including the critical ratio one. -/
theorem logarithmic (hl : S.Limit φ u) (hb : PowerAngles b₀ β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (n : ℕ) (hε : 0 < ε) :
    ∃ F : Finset (ℕ × ℝ),
      Covers (singular u) (fun i => dy (n+i)^ν₀) F ∧
      (∑ z ∈ F, dy (n+z.1)^(-2-γ-ν₀)*((n+z.1:ℕ)+1:ℝ)) < ε := by
  have hh : Fine (singular u) ν₀ (-2-γ-ν₀) (fun i => 1/(i+1:ℝ)) := by
    refine fine hl hb hc (fun _ => by positivity)
      (fun i k h => one_div_le_one_div_of_le (by positivity) (by gcongr)) ?_
    rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨F,hF,hc⟩ := hh n ε hε
  exact ⟨F,hF,by simpa only [one_div,div_inv_eq_mul] using hc⟩

end TimeContent
end FengWangKac.Boltzmann.Continuation.Viscosity
