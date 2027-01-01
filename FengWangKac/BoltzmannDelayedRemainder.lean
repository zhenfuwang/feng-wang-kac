import FengWangKac.BoltzmannDelayedGrid

/-! # A bound on the accumulated error at the natural space and time scales -/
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

theorem halve (hq : 2 ≤ q) (hH : 0 < H) (n : ℕ) :
    2 * lag H n^(1-q) ≤ lag H (n+1)^(1-q) := by
  have hp := lag_pos hH (n+1)
  rw [← twice H n,Real.mul_rpow zero_le_two hp.le,← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [mul_comm,← Real.rpow_add_one two_pos.ne']
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

theorem term (hH : 0 < H) (hρ : 0 < ρ) (q : ℝ) (i : ℕ)
    (he : G * lag H (i+1)^q ≤ K) :
    G * ((lag H i - lag H (i+1)) * ρ^(γ+4)) ≤ K * ρ^(γ+4) * lag H (i+1)^(1-q) := by
  have hh := lag_pos hH (i+1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ρ^(γ+4))) (by positivity))
  rw [show lag H i - lag H (i+1) = lag H (i+1) by linarith only [twice H i],
    mul_right_comm _ (ρ^(γ+4)),mul_assoc G,
    ← Real.rpow_add hh,show q+(1-q) = 1 by ring,Real.rpow_one]
  exact le_of_eq (by ring)

theorem remainder_bound (hH : 0 < H) (hK : 0 < K) (hρ : 0 < ρ) (hq : 2 ≤ q)
    (n : ℕ) (he : ∀ i ≤ n,
      growth b γ u s (lag H) (fun _ => ρ) i * lag H i^q ≤ K) :
    remainder b γ u s (lag H) (fun _ => ρ) n ≤
      2 * (K * ρ^(γ+4)) * lag H n^(1-q) := by
  induction n with
  | zero =>
    have h₀ := lag_pos hH 0
    rw [remainder,Finset.sum_range_zero]
    positivity
  | succ n ih =>
    rw [remainder,Finset.sum_range_succ]
    have hi := ih fun i h => he i (Nat.le_succ_of_le h)
    have hh := (add_le_add hi (term (γ := γ) hH hρ q n (he (n+1) le_rfl)))
    refine hh.trans ?_
    linarith only [mul_le_mul_of_nonneg_left (halve hq hH n)
      (show 0 ≤ K*ρ^(γ+4) by positivity)]

theorem natural (ha : 0 < A) (he : γ+2 = -A) (hτ : 0 < τ) :
    (τ^(A⁻¹))^(γ+4) * τ^(1-2/A) = 1 := by
  rw [← Real.rpow_mul hτ.le,← Real.rpow_add hτ]
  have hx : γ = -A-2 := by linarith
  rw [show A⁻¹*(γ+4)+(1-2/A) = 0 by rw [hx];field_simp;ring,Real.rpow_zero]

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
