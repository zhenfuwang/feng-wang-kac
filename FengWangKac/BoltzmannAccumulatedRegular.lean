import FengWangKac.BoltzmannAccumulatedShift

/-! # Absolute summability of the nested costs at regular times -/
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

theorem cost_nn (hl : S.Limit φ u) (hj : 0 < j) (ht : 0 ≤ T) (hH : 0 < H)
    (i : ℕ) : 0 ≤ cost u γ j ν₀ T H i :=
  intervalIntegral.integral_nonneg (start_mem ht hH ν₀ i).2 fun _ _ => charge_nn hl hj _ _

theorem cost_small (hl : S.Limit φ u) (hj : 0 < j) (ht : 0 ≤ T) (hH : 0 < H)
    (hs : ∀ t ∈ Ioo (T-H*dy i^ν₀) T, Small (u t) κ j 1 (dy i)) :
    cost u γ j ν₀ T H i ≤ T * dy i^(γ+κ) := by
  have hi := start_mem ht hH ν₀ i
  have hr := radius_pos i
  have he : (∫ _ in start ν₀ T H i..T, dy i ^ (γ+κ)) ≤ T * dy i^(γ+κ) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hi.1) (Real.rpow_nonneg hr.le _)
  refine le_trans (intervalIntegral.integral_mono_on_of_le_Ioo hi.2
    ((charge_cont hl hj i).intervalIntegrable _ _) intervalIntegrable_const ?_) he
  intro t hh
  have hx := hs t ⟨lt_of_le_of_lt (le_max_right _ _) hh.1,hh.2⟩
  rw [charge,max_eq_right (hi.1.trans hh.1.le),Real.rpow_add hr]
  refine mul_le_mul_of_nonneg_left (peak_le fun x => ?_) (Real.rpow_nonneg hr.le _)
  simpa only [mass,one_mul] using hx x

theorem summable (hl : S.Limit φ u) (hj : 0 < j) (ht : 0 < T) (hH : 0 < H)
    (hn : 0 < ν₀) (hs : LocallyBounded u T) :
    Summable (cost u γ j ν₀ T H) := by
  let κ := (3-γ)/2
  have hk : κ < 3 := by unfold κ; linarith only [S.soft.1]
  have hp : 0 < γ + κ := by unfold κ; linarith only [S.soft.1]
  obtain ⟨r,hr,hh⟩ := (WindowMass.from_regular hl ht hs hn hj hk one_pos H).test hl ht hn hj one_pos
  have h₁ : (0:ℝ) < 1/2 := by norm_num
  have h₂ := Real.rpow_lt_one h₁.le (by norm_num : (1:ℝ)/2 < 1) hp
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (Real.rpow_nonneg h₁.le _) h₂).mul_left T) ?_
  filter_upwards [MassTime.radius_limit.eventually (ge_mem_nhds hr)] with i hi
  rw [Real.norm_of_nonneg (cost_nn hl hj ht.le hH i)]
  refine (cost_small hl hj ht.le hH (hh _ ⟨radius_pos i,hi⟩)).trans_eq ?_
  rw [MassTime.radius,← Real.rpow_natCast_mul h₁.le,← Real.rpow_mul_natCast h₁.le,mul_comm (i:ℝ)]

theorem sparse_of_summable (hl : S.Limit φ u) (hj : 0 < j) (ht : 0 ≤ T) (hH : 0 < H)
    (hδ : 0 < δ) (hs : Summable (cost u γ j ν₀ T H)) : Sparse u γ j ν₀ T H δ := by
  apply Eventually.frequently
  filter_upwards [(grows hδ).eventually
    (eventually_ge_atTop (∑' i, cost u γ j ν₀ T H i))] with n hn
  exact (hs.sum_le_tsum (Finset.range n) fun i _ => cost_nn hl hj ht hH i).trans hn

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
