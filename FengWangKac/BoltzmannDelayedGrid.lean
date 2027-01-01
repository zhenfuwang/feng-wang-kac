import FengWangKac.BoltzmannDelayedCriterion

/-! # Geometric lags and telescoping gradient actions -/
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

def lag (H : ℝ) (n : ℕ) := H*(1/2:ℝ)^n

theorem lag_pos (hH : 0 < H) (n : ℕ) : 0 < lag H n := by unfold lag; positivity

theorem twice (H : ℝ) (i : ℕ) : 2 * lag H (i+1) = lag H i := by
  rw [lag,lag,pow_succ]
  ring

theorem grid (hH : 0 < H) (hR : ∀ i, 0 < R₂ i) : Schedule (lag H) R₂ := by
  refine ⟨lag_pos hH,antitone_nat_of_succ_le (fun i => ?_),hR⟩
  linarith only [twice H i,lag_pos hH (i+1)]

theorem lag_limit (H : ℝ) : Tendsto (lag H) atTop (𝓝 0) := by
  simpa only [lag,mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul H

theorem sum_action (hl : S.Limit φ u) (hs : 0 ≤ s) (hH : 0 < H) (hρ : 0 < ρ) (n : ℕ) :
    (∑ i ∈ Finset.range n, bill b γ u s (lag H) (fun _ => ρ) i) =
      action b γ u (s+lag H n) (s+H) ρ := by
  induction n with
  | zero => simp [lag,action]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,bill,action,action,action,← mul_add]
    rw [add_comm (∫ r in Ioc (s+lag H n) (s+H), GradientChaos.price γ ρ (u r))]
    have h := grid hH (R₂ := fun _ => ρ) (fun _ => hρ)
    have hh : s+lag H n ∈ Icc (s+lag H (n+1)) (s+H) :=
      ⟨add_le_add_left (h.order (Nat.le_succ n)) _,add_le_add_left
        (by simpa [lag] using h.order (Nat.zero_le n)) _⟩
    exact congrArg (_ * ·) (segment_add (GradientChaos.price_int hl
      (add_nonneg hs (lag_pos hH _).le) hρ _) hh).symm

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
