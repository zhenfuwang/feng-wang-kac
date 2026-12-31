import FengWangKac.BoltzmannHSLmGap
import FengWangKac.BoltzmannHSLmMix
import FengWangKac.BoltzmannContinuationRates

/-! # Subcritical exponents approaching an arbitrary very soft exponent from above -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



def fraction (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem fraction_range (n : ℕ) : fraction n ∈ Ioc 0 1 := by
  unfold fraction
  exact ⟨by positivity,div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))⟩

theorem fraction_limit : Tendsto fraction atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def exponent (γ : ℝ) (n : ℕ) := γ + (-2 - γ) * fraction n

theorem exponent_limit (γ : ℝ) : Tendsto (exponent γ) atTop (𝓝 γ) := by
  simpa only [exponent,mul_zero,add_zero] using
    (fraction_limit.const_mul (-2 - γ)).const_add γ

theorem exponent_range (hγ : γ < -2) (n : ℕ) : exponent γ n ∈ Ioc γ (-2) := by
  have hh := sub_pos.mpr hγ
  have h := fraction_range n
  exact ⟨lt_add_of_pos_right _ (mul_pos hh h.1),by
    unfold exponent
    linarith only [mul_le_of_le_one_right hh.le h.2]⟩

theorem exponent_soft (hγ : VerySoft γ) (h : γ < -2) (n : ℕ) :
    VerySoft (exponent γ n) :=
  ⟨hγ.1.trans (exponent_range h n).1,(exponent_range h n).2⟩

def constant (γ : ℝ) (n : ℕ) := exponent γ n ^ 2 / 4

theorem constant_positive (hγ : γ < -2) (n : ℕ) : 0 < constant γ n :=
  div_pos (sq_pos_of_ne_zero (show exponent γ n ≠ 0 from
    (lt_of_le_of_lt (exponent_range hγ n).2 (by norm_num : (-2:ℝ) < 0)).ne)) (by norm_num)

theorem constant_slack (hγ : γ < -2) (hd : γ^2 ≤ 4*Λ) (n : ℕ) : constant γ n < Λ := by
  have hs := exponent_range hγ n
  unfold constant
  nlinarith only [hd,mul_neg_of_pos_of_neg (sub_pos.mpr hs.1)
    (show exponent γ n + γ < 0 by linarith only [hs.2,hγ])]

def size (b b₁ : Angular) (γ Λ : ℝ) (n : ℕ) :=
  min (fraction n) (tolerance b b₁ Λ (constant γ n))

theorem size_range (b b₁ : Angular) (hγ : γ < -2) (hd : γ^2 ≤ 4*Λ) (n : ℕ) :
    size b b₁ γ Λ n ∈ Ioc 0 1 :=
  ⟨lt_min (fraction_range n).1
    (tolerance_pos b b₁ (constant_positive hγ n) (constant_slack hγ hd n)),
    (min_le_left _ _).trans (fraction_range n).2⟩

theorem size_limit (b b₁ : Angular) (hγ : γ < -2) (hd : γ^2 ≤ 4*Λ) :
    Tendsto (size b b₁ γ Λ) atTop (𝓝 0) :=
  squeeze_zero (fun n => (size_range b b₁ hγ hd n).1.le)
    (fun _ => min_le_left _ _) fraction_limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
