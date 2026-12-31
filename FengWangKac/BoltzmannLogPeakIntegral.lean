import FengWangKac.BoltzmannLogPeakTerm

/-! # Bounding the mean cost by the truncated critical integral -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LogPeak
open RightPeak MassTime

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

def charge (f : Velocity → ℝ) (s T A b₁ : ℝ) (Z₁ : ℝ → ℝ) (n : ℕ) :=
  multiplier f A b₁ * ∫ t in Ioc s T, term A b₁ Z₁ n t

theorem charge_nn (hz : ∀ t, 0 < Z₁ t) (f : Velocity → ℝ)
    (s T A b₁ : ℝ) (n : ℕ) : 0 ≤ charge f s T A b₁ Z₁ n :=
  mul_nonneg (multiplier_pos _ _ _).le (integral_nonneg (term_nn hz _ _ _))

theorem integral_sum (ha : 0 < A) (hb : A < b₁)
    (hm : Measurable Z₁) (hz : ∀ t, 0 < Z₁ t)
    (s T : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∫ t in Ioc s T, term A b₁ Z₁ i t) ≤
    cost (increasing A) (decreasing A b₁) * ∫ t in Ioc s T, trunc A Z₁ n t := by
  have hi (i : ℕ) (_ : i ∈ Finset.range n) := term_int hm hz A b₁ s T i
  rw [← integral_finset_sum _ hi,← integral_const_mul]
  refine integral_mono (integrable_finset_sum _ hi) ((trunc_int hm hz A s T n).const_mul _)
    (fun t => ?_)
  have ht := hz t
  exact sum_bound (increasing_gt ha) (decreasing_mem hb)
    (by positivity : 0 ≤ Z₁ t ^ b₁) (by positivity : 0 ≤ Z₁ t ^ A)
    (profile_le ha hb ht) n

theorem cost_sum (ha : 0 < A) (hb : A < b₁)
    (hm : Measurable Z₁) (hz : ∀ t, 0 < Z₁ t)
    (h : ∀ n : ℕ, 0 < n → (∫ t in Ioc s T, trunc A Z₁ n t) ≤ K*n)
    (f : Velocity → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, charge f s T A b₁ Z₁ i) ≤
      multiplier f A b₁ * cost (increasing A) (decreasing A b₁) * K * n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have hc := cost_pos (increasing_gt ha) (decreasing_mem hb).2
  unfold charge
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((integral_sum ha hb hm hz s T n).trans
    (mul_le_mul_of_nonneg_left (h n hn) hc.le)) (multiplier_pos f A b₁).le).trans_eq ?_
  ring

end LogPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
