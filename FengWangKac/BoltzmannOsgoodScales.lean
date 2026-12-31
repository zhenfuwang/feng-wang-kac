import FengWangKac.BoltzmannOsgoodRight

/-! # Geometric truncation of the singular collision rate -/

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
variable {T₀ f₀ L₂ R₁ r₀' α₀ Z₀ : ℝ}

def cutBase (γ : ℝ) := (1/4:ℝ) ^ (γ+3)⁻¹
def cutRadius (γ : ℝ) (n : ℕ) := 2 * cutBase γ ^ n
def cutRatio (γ : ℝ) := cutBase γ ^ (γ+2)
def cutPrice (b : Angular) (γ I : ℝ) := discarded b γ I 2

theorem cutBase_pos (γ : ℝ) : 0 < cutBase γ := by unfold cutBase; positivity
theorem cutRadius_pos (γ : ℝ) (n : ℕ) : 0 < cutRadius γ n := by
  have hp := cutBase_pos γ
  unfold cutRadius
  positivity
theorem cutRatio_pos (γ : ℝ) : 0 < cutRatio γ :=
  Real.rpow_pos_of_pos (cutBase_pos _) _

theorem cutRatio_gt (hγ : VerySoft γ) (ha : γ < -2) : 1 < cutRatio γ := by
  have hp : 0 < γ+3 := by linarith [hγ.1]
  have hl : cutBase γ < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hp)
  unfold cutRatio
  rw [← Real.rpow_zero (cutBase γ)]
  exact Real.rpow_lt_rpow_of_exponent_gt (cutBase_pos _) hl (by linarith)

theorem cutRadius_power (γ : ℝ) (n : ℕ) : (cutRadius γ n/2)^(2*γ+2-(-2)) =
    (cutRatio γ ^ n)^2 := by
  have hp := cutBase_pos γ
  rw [cutRadius,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),cutRatio,
    show 2*γ+2-(-2) = (γ+2)*2 by ring, Real.rpow_mul (by positivity),
    Real.rpow_two,← Real.rpow_natCast_mul hp.le,mul_comm (n:ℝ),Real.rpow_mul_natCast hp.le]
theorem discarded_radius (b : Angular) (hγ : VerySoft γ) (I : ℝ) (n : ℕ) :
    discarded b γ I (cutRadius γ n) = (1/4:ℝ)^n * cutPrice b γ I := by
  have hp : 0 < γ+3 := by linarith [hγ.1]
  have he : cutBase γ ^ (γ+3) = 1/4 := by
    rw [cutBase,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/4),inv_mul_cancel₀ hp.ne',Real.rpow_one]
  have hg := cutBase_pos γ
  unfold cutPrice discarded discardedCost cutRadius
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg hg.le _),
    ← Real.rpow_natCast_mul hg.le, mul_comm (n:ℝ),Real.rpow_mul hg.le,
    Real.rpow_natCast,he]
  ring

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
