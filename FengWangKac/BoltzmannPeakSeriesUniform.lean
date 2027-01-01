import FengWangKac.BoltzmannPeakSeriesLimit

/-! # Uniform endpoint summability of the maximal truncated inverse moments -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

def level (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) := 1+peak f κ n

def massRatio (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) :=
  (MassTime.radius n)^(κ-2) * level f κ n

theorem level_one (hf : Density f) (hk : 0 < κ) (n : ℕ) : 1 ≤ level f κ n :=
  le_add_of_nonneg_right (peak_nn hf hk n)

theorem level_pos (hf : Density f) (hk : 0 < κ) (n : ℕ) : 0 < level f κ n :=
  one_pos.trans_le (level_one hf hk n)

theorem level_budget (hf : Density f) (hk : 0 < κ) (n : ℕ) :
    Budget f (MassTime.radius n) κ (level f κ n) :=
  fun x => (peak_budget hf hk n x).trans (le_add_of_nonneg_left one_pos.le)

theorem ratio_pos (hf : Density f) (hk : 0 < κ) (n : ℕ) : 0 < massRatio f κ n :=
  mul_pos (Real.rpow_pos_of_pos (MassTime.radius_pos n) _) (level_pos hf hk n)

theorem partial_bound (hl : S.Limit φ u) (ht : 0 ≤ t) (hk : 2 < κ) (hu : κ < 3) (n : ℕ) :
    (∑ i ∈ Finset.range n, massRatio (u t) κ i) ≤
      (1-(2:ℝ)^(-(κ-2)))⁻¹+2*(constant (κ/2)*information f) := by
  have hp : 0 < κ := by linarith
  choose X hX using choice (hl.density t ht) hp
  have he : (2:ℝ)^(-(κ-2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (by linarith)
  have h₀ := summable_geometric_of_lt_one (by positivity) he
  have h₁ := h₀.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by positivity) he] at h₁
  refine le_trans ?_ (add_le_add h₁ (mul_le_mul_of_nonneg_left
    (moving hl ht hk hu X n) zero_le_two))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [massRatio,level,← radius_pow]
  have h₂ := mul_le_mul_of_nonneg_left (hX i)
    (Real.rpow_nonneg (MassTime.radius_pos i).le (κ-2))
  linarith only [h₂]

/-- Each velocity center can be selected after the time and scale are fixed.
The bound is common to every time, including any singular time. -/
theorem uniform (hl : S.Limit φ u) (hk : 2 < κ) (hu : κ < 3) (ht : 0 ≤ t) :
    Summable (massRatio (u t) κ) ∧
    (∑' i, massRatio (u t) κ i) ≤ (1-(2:ℝ)^(-(κ-2)))⁻¹+2*(constant (κ/2)*information f) := by
  have hh := partial_bound hl ht hk hu
  have hi := summable_of_sum_range_le (fun i =>
    (ratio_pos (hl.density _ ht) (show 0 < κ by linarith) i).le) hh
  exact ⟨hi,le_of_tendsto' hi.hasSum.tendsto_sum_nat hh⟩

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
