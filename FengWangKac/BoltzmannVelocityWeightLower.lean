import FengWangKac.BoltzmannVelocityWeightScheme
import FengWangKac.BoltzmannHSLqGlobal

/-! # Lower semicontinuity for unbounded velocity multipliers on physical gradients -/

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
namespace WeightedLimit

open Fisher Fisher.Weighted Fisher.VelocityWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}

/-- The multiplier can grow arbitrarily fast. Use bounded multipliers on
the weak gradients and remove the truncation after passing to the limit. -/
theorem lower (h : S.Limit φ u) (ht : 0 ≤ t) (hg : Measurable g)
    (hn : ∀ v, 0 ≤ g v) :
    squareIntegral volume (g • canonical (u t)) ≤
      liminf (fun n => squareIntegral volume (g • S.gradients φ t n)) atTop := by
  have hv : Varying volume (fun _ => g) g :=
    ⟨fun _ => hg,hg,ae_of_all _ fun _ => tendsto_const_nhds⟩
  have ha (v) : |g v| ≤ g v := (abs_of_nonneg (hn v)).le
  apply lower_of_ultra
  intro 𝒰 hu K hk
  exact ((h.weak_gradient ht (h.canonical_slice ht) hu).reduce_scale hu hv hv
    (fun _ => ha) ha).lower hk

def quadratic (v : Velocity) := 1 + ‖v‖^2

theorem quadratic_pos (v : Velocity) : 0 < quadratic v := by unfold quadratic; positivity

theorem smooth_value (hf : LogSlice f c C a A L) :
    squareIntegral volume (quadratic • halfGradient f) = ENNReal.ofReal (info f) := by
  have hs (v) : ‖(quadratic • halfGradient f) v‖^2 =
      4 * (Weighted.weight v * energyDensity (amplitude f) v) := by
    change ‖quadratic v • halfGradient f v‖^2 = _
    rw [norm_smul,Real.norm_of_nonneg (quadratic_pos v).le,mul_pow,half_square hf]
    unfold quadratic Weighted.weight
    ring
  unfold squareIntegral info
  simp_rw [hs]
  rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
    ((weighted_energy_int hf).const_mul 4) (ae_of_all _ fun v =>
      mul_nonneg (by norm_num) (mul_nonneg (Weighted.weight_pos v).le (sq_nonneg _)))]

theorem information (h : S.Limit φ u) (ht : 0 ≤ t) :
    squareIntegral volume (quadratic • canonical (u t)) ≤
      liminf (fun n => ENNReal.ofReal (info (S.path (φ n) t))) atTop := by
  have he (n) : squareIntegral volume (quadratic • S.gradients φ t n) =
      ENNReal.ofReal (info (S.path (φ n) t)) := by
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht
    exact smooth_value hf
  simp_rw [← he]
  exact lower h ht (by unfold quadratic; fun_prop) (fun v => (quadratic_pos v).le)

end WeightedLimit
end Continuation.Viscosity
end FengWangKac.Boltzmann
