import FengWangKac.BoltzmannBalanceTailRates

/-! # Transport below the transition height on the time scale of the clipped loss -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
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

open HighTail (index index_mem)

def duration (b : Angular) (γ P K X V₀ : ℝ) := HighTail.threshold b / rate γ P K X V₀

theorem duration_pos (b : Angular) (γ P : ℝ) (hK : 0 < K) (hX : 0 < X) (hV : 0 < V₀) :
    0 < duration b γ P K X V₀ :=
  div_pos (HighTail.threshold_pos b) (rate_pos γ P hK hX hV)

theorem cheap (he : 0 < exponent γ P) (hK : 0 < K) (hX : 0 < X)
    (hM : 0 < M) (hm : M ≤ V₀) (hd : T-s ≤ duration b γ P K X V₀) (ht : s ≤ T) :
    2*b.betaTwo*(∫ _ in Ioc s T, rate γ P K X M) < log 2 := by
  have hp := b.second_pos
  have hu : rate γ P K X M ≤ rate γ P K X V₀ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le hm he.le) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht)
  have ha := hh.trans ((le_div_iff₀ (rate_pos γ P hK hX (hM.trans_le hm))).mp hd)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (by positivity)) ?_
  have hv : 8*b.betaTwo*HighTail.threshold b = log 2 :=
    mul_div_cancel₀ _ (by positivity)
  linarith only [hv,Real.log_pos (by norm_num : (1:ℝ) < 2)]

theorem halved (hM : 0 < M) (X P : ℝ) :
    2*(X/2^P*(M/2)^(1-P)) = X*M^(1-P) := by
  rw [Real.div_rpow hM.le (by norm_num),Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  field_simp

theorem low (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t)
    (he : 0 < exponent γ P) (hK : 0 < K) (hX : 0 < X) (hM : 0 < M)
    (hm : M ≤ V₀) (hd : t-s ≤ duration b γ P K X V₀)
    (h : Decay (u s) P (X/2^P))
    (hh : ∀ y ∈ Icc s t, CappedLoss.Bound (u y) γ M (rate γ P K X M)) :
    tail M (u t) ≤ X*M^(1-P) := by
  have ha := rate_pos γ P hK hX hM
  have hz : CappedLoss.Majorant u γ (2*(M/2)) s t (fun _ => rate γ P K X M) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    refine ⟨integrable_const _,ae_of_all _ (fun _ => ha.le),?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hh y (Ioc_subset_Icc_self hy)
  have hc := HighTail.double hl hs (right_mem_Icc.mpr ht) (half_pos hM) hz
    (cheap he hK hX hM hm hd ht)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_left (h _ (half_pos hM)) zero_le_two).trans_eq
    (halved hM X P))

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
