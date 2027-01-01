import FengWangKac.BoltzmannDelayedSmall

/-! # Vanishing comparison costs on the dyadic time intervals -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

theorem scale_limit (ha : 0 < A) (H c : ℝ) : Tendsto (scale H A c) atTop (𝓝 0) := by
  have h := (lag_limit H).comp (tendsto_add_atTop_nat 1)
  simpa only [scale,Function.comp_def,Real.zero_rpow (inv_pos.mpr ha).ne',mul_zero]
    using (h.rpow_const (p := A⁻¹) (Or.inr (inv_pos.mpr ha).le)).const_mul c

theorem scale_lag (ha : 0 < A) (hH : 0 < H) (hc : 0 < c) (n : ℕ) :
    lag H n = (2/c^A) * (scale H A c n)^A := by
  rw [scale,Real.mul_rpow hc.le (Real.rpow_nonneg (lag_pos hH (n+1)).le _),
    Real.rpow_inv_rpow (lag_pos hH _).le ha.ne',← mul_assoc,div_mul_cancel₀ _ (by positivity),
    twice]

/-- The integrated coefficient on a single interval tends to zero for every
fixed positive cutoff multiplier, even at a singular initial time. -/
theorem bill_limit (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hc : 0 < c) :
    Tendsto (bill b γ u s (lag H) (scale H A c)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun i =>
    hx.trans_le (action_nn hl (add_nonneg hs (lag_pos hH _).le) _ (scale_pos hH hc _ _)),
    fun ε hε => ?_⟩
  obtain ⟨d,hd,h⟩ := small_action hl hs ha he (show 0 < 2/c^A by positivity) (half_pos hε)
  filter_upwards [(scale_limit ha H c).eventually (gt_mem_nhds hd)] with i hi
  have h₁ := lag_pos hH (i+1)
  have h₂ := twice H i
  exact (h _ ⟨scale_pos hH hc A i,hi⟩ (s+lag H (i+1)) (by linarith only [h₁])
    (s+lag H i) (by linarith only [h₁,h₂])
    (by rw [add_sub_cancel_left,← scale_lag ha hH hc])).trans_lt (half_lt_self hε)

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
