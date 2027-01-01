import FengWangKac.BoltzmannAccumulatedFirst

/-! # Changing the time window by a finite shift of the dyadic scales -/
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

theorem shift_total (hl : S.Limit φ u) (hj : 0 < j) (ht : 0 ≤ T) (hL : 0 < L)
    (h : L * dy p^ν₀ ≤ H) (n : ℕ) :
    total u γ j ν₀ T L (p+n) ≤ total u γ j ν₀ T L p + dy p ^ γ * total u γ j ν₀ T H n := by
  unfold total
  rw [Finset.sum_range_add,Finset.mul_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => shift_cost hl hj ht hL h i)

theorem Sparse.shifted (hl : S.Limit φ u) (hj : 0 < j) (ht : 0 ≤ T) (hL : 0 < L)
    (h : L * dy p^ν₀ ≤ H) (hε : 0 < ε) (he : dy p^γ * δ ≤ ε/2)
    (hs : Sparse u γ j ν₀ T H δ) : Sparse u γ j ν₀ T L ε := by
  have hh := (grows (half_pos hε)).eventually (eventually_ge_atTop (total u γ j ν₀ T L p))
  have h' : Tendsto (fun n : ℕ => p+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n p) tendsto_id
  apply h'.frequently
  apply (hs.and_eventually hh).mono
  rintro n ⟨hz,hp⟩
  refine (shift_total hl hj ht hL h n).trans ?_
  have hi := (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg (radius_pos p).le γ))
  rw [← mul_assoc] at hi
  refine (add_le_add hp (hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)))).trans ?_
  dsimp only
  push_cast
  linarith only [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) p)]

theorem shorter (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hH : 0 < H) :
    ∃ δ > (0:ℝ), ∀ T > (0:ℝ), Sparse u γ (3/ν₀) ν₀ T H δ → LocallyBounded u T := by
  obtain ⟨L,hL,ε,hε,hr⟩ := first hl hb hc
  have hn := hb.exponent.1
  have hs : Tendsto (fun p => L * dy p^ν₀) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hn.ne',mul_zero] using
      ((MassTime.radius_limit.rpow_const (Or.inr hn.le)).const_mul L)
  obtain ⟨p,hp⟩ := (hs.eventually (ge_mem_nhds hH)).exists
  have h₀ := radius_pos p
  refine ⟨(ε/2)/(dy p^γ),by positivity,fun T ht h => hr T ht ?_⟩
  exact h.shifted hl (by positivity) ht.le hL hp hε (mul_div_cancel₀ _ (by positivity)).le

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
