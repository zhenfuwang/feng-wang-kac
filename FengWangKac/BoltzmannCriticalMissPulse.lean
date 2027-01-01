import FengWangKac.BoltzmannCriticalMissCriterion

/-! # Persistent excess at every sufficiently large relative height -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

/-- A full interval above the specified relative height, with duration and
distance to the terminal time both on the inverse-frequency scale. -/
def Pulse (u : ℝ → Velocity → ℝ) (T P e θ c H M X : ℝ) : Prop :=
  ∃ t ∈ Ico (T-H/(X^θ*M^e)) T, 0 ≤ t-c/(X^θ*M^e) ∧
    ∀ s ∈ Icc (t-c/(X^θ*M^e)) t, X*M^(1-P) < tail M (u s)

theorem pulse_of_lasts
    (he : e = BalanceTail.exponent γ P) (hX : 0 < X) (hM : 0 < M)
    (h : Lasts u T M ((2^P*X)*M^(1-P)) (frequency γ P (2^P*X) M) c 1) :
    Pulse u T P e (index γ) (c/2) (1/2) (M/2) X := by
  have h₀ : frequency γ P (2^P*X) M = 2*(X^(index γ)*(M/2)^e) := by
    have h₁ : P*index γ = 1-e := by rw [he,BalanceTail.exponent]; ring
    rw [frequency,Real.mul_rpow (by positivity) hX.le,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),h₁,
      Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one,
      Real.div_rpow hM.le (by norm_num),he]
    ring
  have h₁ : 2^P*X*M^(1-P)/2 = X*(M/2)^(1-P) := by rw [previous hM]; ring
  unfold Lasts at h
  rw [h₀,h₁,← div_div,← div_div c] at h
  exact h

theorem pulses (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3) (ha : 0 < BalanceTail.exponent γ P)
    (hk : Prices γ P (Fisher.information f) K) (N : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∃ M ≥ N, 0 < M ∧
      Pulse u T P (BalanceTail.exponent γ P) (index γ) (length b γ P K 1/2) (1/2) M X := by
  let U := max 1 (2*N)
  have hu : 1 ≤ U := le_max_left _ _
  have h₀ := (mean_criterion hl hb hc ht).not.mpr hs
  obtain ⟨B,hB,hb'⟩ := CriticalWindow.cubic_start hl hp
  have h₂ : 0 < (2:ℝ)^P := by positivity
  have hx := (tendsto_rpow_atTop (index_mem S.soft).1).comp
    (tendsto_id.const_mul_atTop h₂)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop ((B*U^(P-3))/2^P),
    hx.eventually (eventually_ge_atTop (2^(BalanceTail.exponent γ P)/T))] with X hX hx' h₁
  have h₃ := (div_le_iff₀' h₂).mp hx'
  have h₄ := (hb' U hu).1.trans h₃
  obtain ⟨M,hM,hh⟩ := first hl ht hb.exponent.1 h₀ hp he ha hk hu h₄
    (show 0 < 1/(2^P*X)^(index γ) by positivity)
    (fun t h K hK => ((hb' U hu).2 t h K hK).trans
      (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hK.1.le _)))
  have hM' := one_pos.trans_le (hu.trans hM)
  have hR := frequency_pos (mul_pos h₂ hX) hM' γ P
  have hd : 1*2^(BalanceTail.exponent γ P)/frequency γ P (2^P*X) M ≤ T := by
    rw [one_mul,div_le_iff₀ hR,← div_le_iff₀' ht]
    change 2^(BalanceTail.exponent γ P)/T ≤ (2^P*X)^(index γ) at h₁
    exact le_trans h₁ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (hu.trans hM) ha.le))
  exact ⟨M/2,by linarith only [(le_max_right (1:ℝ) (2*N)).trans hM],
    half_pos hM',pulse_of_lasts rfl hX hM' (hh.lasts hl hk h₄ hM' rfl rfl hd)⟩

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
