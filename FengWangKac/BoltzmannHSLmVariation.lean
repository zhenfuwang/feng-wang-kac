import FengWangKac.BoltzmannHSLmConserved

/-! # Pointwise convergence of the angularly compensated collision test -/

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



open Packets (variation)

theorem Adds.weakPair (h : Adds b b₁ b' ε) (hb : b.Folded) (hc : b₁.Folded)
    (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K) (p : Pair) :
    Boltzmann.weakPair b' ψ p = Boltzmann.weakPair b ψ p +
      ε * Boltzmann.weakPair b₁ ψ p := by
  have he : weakAngle b' ψ p = fun σ => weakAngle b ψ p σ + ε * weakAngle b₁ ψ p σ := by
    funext σ
    unfold weakAngle
    rw [h]
    ring
  unfold Boltzmann.weakPair
  rw [he,integral_add (hK.angle_integrable hd hb p) ((hK.angle_integrable hd hc p).const_mul _),
    integral_const_mul]
  ring

namespace Scheme
variable (S : Scheme b γ f)

theorem angle_bound (n : ℕ) : (S.law n).betaTwo ≤ b.betaTwo + S.extra.betaTwo := by
  rw [(S.adds n).second]
  exact add_le_add le_rfl (mul_le_of_le_one_left S.extra.second_pos.le (S.range n).2)

theorem angle_limit (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K) (p : Pair) :
    Tendsto (fun n => weakPair (S.law n) ψ p) atTop (𝓝 (weakPair b ψ p)) := by
  have h := (S.small.mul_const (weakPair S.extra ψ p)).const_add (weakPair b ψ p)
  rw [zero_mul,add_zero] at h
  exact h.congr' (Eventually.of_forall fun n =>
    ((S.adds n).weakPair S.base.folded S.first.folded hd hK p).symm)

theorem variation_limit (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K) (p : Pair) :
    Tendsto (fun n => variation (S.law n) (exponent γ n) ψ p) atTop
      (𝓝 (variation b γ ψ p)) := by
  have hr : Tendsto (fun n => speed p ^ exponent γ n) atTop (𝓝 (speed p ^ γ)) := by
    by_cases h : speed p = 0
    · have hn (n) : exponent γ n ≠ 0 := by linarith only [(S.kinetic n).2]
      simp_rw [h,Real.zero_rpow (show γ ≠ 0 by linarith only [S.below]),
        fun n => Real.zero_rpow (hn n)]
      exact tendsto_const_nhds
    exact (Real.continuousAt_const_rpow h).tendsto.comp (exponent_limit γ)
  exact hr.mul (S.angle_limit hd hK p)

theorem variation_bound (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K) (n : ℕ) (p : Pair) :
    ‖variation (S.law n) (exponent γ n) ψ p‖ ≤
      K*(b.betaTwo + S.extra.betaTwo) * speed p ^ (exponent γ n + 2) := by
  have hp := speed_nonneg p
  refine (Packets.variation_norm (S.first_law n).folded _ hd hK p).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (S.angle_bound n) hK.nonneg) ?_
      (radialFactor_nonneg _ hp) (mul_nonneg hK.nonneg
        (add_pos b.second_pos S.extra.second_pos).le))
  rcases hp.eq_or_lt with h | h
  · rw [← h,radialFactor,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact Real.rpow_nonneg (le_refl _) _
  exact (radialFactor_eq _ h).le

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
