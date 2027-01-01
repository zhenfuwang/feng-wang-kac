import FengWangKac.BoltzmannDelayedMoving

/-! # The truncation tied to the remaining time and its geometric error -/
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

def scale (H A c : ℝ) (i : ℕ) := c * lag H (i+1)^(A⁻¹)

theorem scale_pos (hH : 0 < H) (hc : 0 < c) (A : ℝ) (i : ℕ) :
    0 < scale H A c i := mul_pos hc (Real.rpow_pos_of_pos (lag_pos hH (i+1)) _)

theorem scale_step (hH : 0 < H) (hc : 0 < c) (ha : 0 < A) (he : γ+2 = -A)
    (α : ℝ) (i : ℕ) :
    ((2:ℝ)^(2/A-α)-1) * (scale H A c i^(γ+4) * lag H (i+1)^(1-α)) =
    c^(γ+4) * (lag H i^(2/A-α) - lag H (i+1)^(2/A-α)) := by
  have ht := lag_pos hH (i+1)
  have h : scale H A c i^(γ+4) * lag H (i+1)^(1-α) =
      c^(γ+4) * lag H (i+1)^(2/A-α) := by
    rw [scale,Real.mul_rpow hc.le (by positivity),mul_assoc,
      show 1-α = (1-2/A)+(2/A-α) by ring,Real.rpow_add ht,← mul_assoc
        ((lag H (i+1)^(A⁻¹))^(γ+4)),natural ha he ht,one_mul]
  rw [h,← twice H i,Real.mul_rpow zero_le_two ht.le]
  ring

theorem scale_cost (hH : 0 < H) (hc : 0 < c) (ha : 0 < A) (he : γ+2 = -A)
    (α : ℝ) (n : ℕ) :
    ((2:ℝ)^(2/A-α)-1) * cost γ H α (scale H A c) n =
      c^(γ+4) * (H^(2/A-α)-lag H n^(2/A-α)) := by
  induction n with
  | zero => simp [cost,lag]
  | succ n ih =>
    unfold cost at *
    rw [Finset.sum_range_succ,mul_add,ih,scale_step hH hc ha he]
    ring

theorem moving_iff (hH : 0 < H) (i : ℕ) :
    (∑ j ∈ Finset.range i, bill b γ u s (lag H) R₂ j) ≤ M + α*(i*log 2) ↔
      growth b γ u s (lag H) R₂ i * lag H i^α ≤ exp M * H^α := by
  have hh : log (lag H i) = log H - i*log 2 := by
    rw [lag,Real.log_mul hH.ne' (by positivity),Real.log_pow,Real.log_div one_ne_zero
      (by norm_num),log_one]
    ring
  rw [growth,← Real.log_le_log_iff (mul_pos (exp_pos _) (Real.rpow_pos_of_pos (lag_pos hH i) _))
    (mul_pos (exp_pos _) (Real.rpow_pos_of_pos hH _)),Real.log_mul (exp_pos _).ne'
      (Real.rpow_pos_of_pos (lag_pos hH i) _).ne',Real.log_mul (exp_pos _).ne'
      (Real.rpow_pos_of_pos hH _).ne',log_exp,log_exp,
    Real.log_rpow (lag_pos hH i),Real.log_rpow hH,hh]
  constructor <;> intro h <;> linarith only [h]

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
