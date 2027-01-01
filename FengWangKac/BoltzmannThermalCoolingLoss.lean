import FengWangKac.BoltzmannThermalCoolingWeight

/-! # Loss at a record height from the distribution estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling
open ThermalTail
open HighTail (index index_mem)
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
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}

theorem clipped (h : Prices γ P (Morrey.price γ+2) K) (hγ : VerySoft γ) (hP : 3 < P)
    (hf : Density f) (hX : 1 ≤ X) (hd : Decay f P X) (i : ℕ) :
    ∀ M > (0:ℝ), M ≤ 2^i → CappedLoss.Bound f γ M (rate γ P K X M) := by
  induction i with
  | zero =>
    rw [pow_zero]
    exact fun M hM hm => ThermalTail.small h hγ hP.le hf hX hM hm
  | succ i ih =>
    intro M hM hm
    rw [pow_succ] at hm
    have he := h.double hγ hf (zero_lt_one.trans_le hX) (half_pos hM)
      (ih _ (half_pos hM) ((div_le_iff₀ zero_lt_two).mpr hm)) (hd _ (half_pos hM))
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he

theorem loss_bound (h : Prices γ P (Morrey.price γ+2) K) (hγ : VerySoft γ) (hP : 3 < P)
    (hf : LogSlice f c C a A L) (hX : 1 ≤ X) (hd : Decay f P X)
    (hm : ∀ w, f w ≤ f v) :
    Continuation.loss γ f v ≤ rate γ P K X (f v) := by
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (f v) (by norm_num : (1:ℝ) < 2)
  have hf' : Density f := ⟨hf.continuous.measurable,fun w => (hf.density.pos w).le,
    hf.density.integrable,hf.density.mass⟩
  have hh := clipped h hγ hP hf' hX hd i _ (hf.density.pos v) hi.le v
  simp only [min_eq_left (hm _)] at hh
  have hj : Expected (powerLaw γ) (fun z => f (v-z)) (rate γ P K X (f v)) := by
    rw [powerLaw_expected]
    simpa only [sub_right_comm v _ v,sub_self,zero_sub,norm_neg] using expectedReflection hh v
  exact (spinLaw_expected γ 0 (hf.continuous.measurable.comp
      (measurable_const.sub measurable_id)) hj).le

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity
