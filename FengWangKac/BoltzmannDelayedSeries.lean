import FengWangKac.BoltzmannDelayedVanishing

/-! # Summability of the amplified error at the critical time exponent -/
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

/-- The first term corresponds to elapsed time H. The error series starts
at index one. -/
def response (b : Angular) (γ A : ℝ) (u : ℝ → Velocity → ℝ) (s H c : ℝ) (n : ℕ) :=
  growth b γ u s (lag H) (scale H A c) n * lag H n^(2/A)

theorem response_pos (hH : 0 < H) (n : ℕ) :
    0 < response b γ A u s H c n :=
  mul_pos (growth_pos n) (Real.rpow_pos_of_pos (lag_pos hH n) _)

theorem response_step (hH : 0 < H) (n : ℕ) :
    response b γ A u s H c (n+1) * (2:ℝ)^(2/A) =
    exp (bill b γ u s (lag H) (scale H A c) n) * response b γ A u s H c n := by
  rw [response,response,growth_succ,mul_assoc,← Real.mul_rpow (lag_pos hH _).le zero_le_two,
    mul_comm (lag H (n+1)),twice]
  ring

theorem response_sum (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hc : 0 < c) :
    Summable (response b γ A u s H c) := by
  let X := (2:ℝ)^(2/A)
  have hX : 1 < X := Real.one_lt_rpow (by norm_num) (by positivity)
  have hx : 0 < X := zero_lt_one.trans hX
  let R := (X+1)/2
  have hr : 1 < R := by unfold R;linarith
  have hh := (bill_limit hl hs ha he hH hc).rexp
  rw [Real.exp_zero] at hh
  refine summable_of_ratio_norm_eventually_le (r := R / X)
    ((div_lt_one hx).mpr (by unfold R;linarith)) ?_
  filter_upwards [hh.eventually (gt_mem_nhds hr)] with n hn
  rw [Real.norm_of_nonneg (response_pos hH _).le,Real.norm_of_nonneg (response_pos hH _).le,
    div_mul_eq_mul_div,le_div_iff₀ hx]
  unfold X
  rw [response_step hH]
  exact mul_le_mul_of_nonneg_right hn.le (response_pos hH n).le

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
