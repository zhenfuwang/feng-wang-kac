import FengWangKac.BoltzmannDelayedExact

/-! # A convergent series bound for the mixture gap on a whole forward interval -/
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

/-- The terminal time is arbitrary in the entire forward interval.
No regularity on its interior is needed. -/
theorem gap_series (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hc : 0 < c) (B : Mixture b γ f I U₀)
    (hz : mixtureGap B u s = 0) (hT : T ∈ Icc s (s+H)) :
    mixtureGap B u T ≤ error b f γ I * total b γ A u s H c := by
  have h₀ := error_nn hl I
  rcases hT.1.eq_or_lt with h|h
  · rw [← h,hz]
    exact mul_nonneg h₀ (mul_nonneg (Real.rpow_nonneg hc.le _)
      (tsum_nonneg fun n => (response_pos hH _).le))
  obtain ⟨δ,hδ,h₁⟩ := Arrival.contact hl hs ha he I zero_lt_one
  have h₂ := (response_sum hl hs ha he hH hc).tendsto_atTop_zero
  have h₃ := (total_limit hl hs ha he hH hc).const_mul (error b f γ I)
  have h₄ := h₂.add h₃
  rw [zero_add] at h₄
  refine ge_of_tendsto h₄ ?_
  filter_upwards [(lag_limit H).eventually (gt_mem_nhds (lt_min hδ (sub_pos.mpr h)))]
    with n hn
  obtain ⟨hd,ht⟩ := lt_min_iff.mp hn
  have hn' := lag_pos hH n
  have hi := h₁ (s+lag H n) ⟨by linarith only [hn'],by linarith only [hd]⟩ _ B
  rw [hz,mul_zero,zero_add,one_mul,add_sub_cancel_left] at hi
  have hw := (grid hH (scale_pos hH hc A)).iterate hl hs
    (T := T) (by simpa only [lag,pow_zero,mul_one] using hT) B n
  rw [min_eq_right (by linarith only [ht] : s+lag H n ≤ T)] at hw
  exact hw.trans (add_le_add (mul_le_mul_of_nonneg_left hi (growth_pos _).le) le_rfl)

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
