import FengWangKac.BoltzmannHSEmScale

/-! # Polynomial velocity growth compatible with the three terms of the critical loss -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

namespace Moderate
open Fisher.LocalCap

variable {i : Fin 3} {v₀ : Velocity} {P Q I J H Y m : ℝ}

def power (γ ν₀ : ℝ) := slack ν₀ * min ((3+γ)/32) (ν₀/16)

theorem power_pos (hγ : VerySoft γ) (hν : 0 < ν₀) : 0 < power γ ν₀ :=
  mul_pos (slack_pos hν) (lt_min (by linarith [hγ.1]) (by linarith))

theorem power_bounds (hγ : VerySoft γ) (hν : 0 < ν₀) (hu : ν₀ ≤ 1) :
    power γ ν₀ ≤ slack ν₀ ∧
    3*power γ ν₀ + (-slack ν₀/4)*(3+γ) < 0 ∧
    3*power γ ν₀ + ((-slack ν₀/4)*γ - slack ν₀*2) < 0 ∧
    3*power γ ν₀ - slack ν₀*ν₀ < 0 ∧
    3*power γ ν₀ - ν₀/4 < 0 := by
  have hs := slack_pos hν
  have hp : power γ ν₀ ≤ slack ν₀ * ((3+γ)/32) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le
  have hv : power γ ν₀ ≤ slack ν₀ * (ν₀/16) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le
  have hx : power γ ν₀ ≤ slack ν₀ :=
    hv.trans (mul_le_of_le_one_right hs.le (by linarith))
  have ht := mul_lt_mul_of_pos_left hγ.1 hs
  refine ⟨hx,?_,?_,?_,?_⟩
  · linarith only [hp,ht]
  · linarith only [hv,ht,mul_le_mul_of_nonneg_left hu hs.le,hs]
  · linarith only [hv,mul_pos hs hν]
  unfold slack at hx
  linarith

def relative (γ ν₀ H P B M : ℝ) :=
  (M^(-slack ν₀/4))^(3+γ) * H + (M^(-slack ν₀/4))^γ * (P/(M^(slack ν₀))^2) +
    (H+B)/(M^(slack ν₀))^ν₀

theorem weighted_relative (hM : 0 < M) (γ ν₀ H P B : ℝ) :
    (M^(power γ ν₀))^3 * relative γ ν₀ H P B M =
      M^(3*power γ ν₀ + (-slack ν₀/4)*(3+γ)) * H +
      M^(3*power γ ν₀ + ((-slack ν₀/4)*γ - slack ν₀*2)) * P +
      M^(3*power γ ν₀ - slack ν₀*ν₀) * (H+B) := by
  unfold relative
  rw [← Real.rpow_mul_natCast hM.le,← Real.rpow_mul_natCast hM.le,
    ← Real.rpow_mul hM.le,← Real.rpow_mul hM.le,← Real.rpow_mul hM.le]
  push_cast
  rw [Real.rpow_add hM,Real.rpow_add hM,Real.rpow_sub hM,Real.rpow_sub hM]
  ring

theorem vanishing {x : ℝ} (hx : x < 0) :
    Tendsto (fun M : ℝ => M^x) atTop (𝓝 0) := by
  simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hx)

theorem weighted_limit (hγ : VerySoft γ) (hν : 0 < ν₀) (hu : ν₀ ≤ 1) (H P B Y : ℝ) :
    Tendsto (fun M : ℝ => Y * ((M^(power γ ν₀))^3 * relative γ ν₀ H P B M) +
      2*M^(3*power γ ν₀ - ν₀/4)) atTop (𝓝 0) := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := power_bounds hγ hν hu
  have ht := (((((vanishing h₁).mul_const H).add ((vanishing h₂).mul_const P)).add
    ((vanishing h₃).mul_const (H+B))).const_mul Y).add ((vanishing h₄).const_mul 2)
  simp only [zero_mul,add_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  rw [weighted_relative hM]

end Moderate


end FengWangKac.Boltzmann.Continuation.Critical
