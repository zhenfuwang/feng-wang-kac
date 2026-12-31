import FengWangKac.BoltzmannVelocityWeightKernels

/-! # Uniform fourth-order Fisher bounds throughout the viscosity scheme -/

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

/-- The exponent and the coefficient are fixed before the index is chosen.
The fourth moment in the charge is bounded even on the infinite interval. -/
theorem growth (S : Scheme b γ f) :
    ∃ B > (0:ℝ), ∀ n, ∀ t ≥ 0,
      1 + info (S.path n t) ≤ (1 + info f) * exp (B*t) := by
  obtain ⟨M,hM,hm⟩ := S.moments 4
  let K := kernelCap S * (1 + Fisher.information f)^3 * (1 + M)^3
  have hK : 0 < K := by
    have := (Fisher.VelocityWeight.price_pos _ _).trans_le (price_bound S 0)
    have := information_nonnegative f
    unfold K
    positivity
  refine ⟨K+1,by positivity,?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht
  obtain ⟨_,_,_,_,hb,hν⟩ := S.angular n
  have hw := Fisher.VelocityWeight.work (S.kinetic n) hb hν (S.gap n) (Scheme.square γ n)
  have hc : ∀ s ∈ Icc 0 t, charge (Fisher.VelocityWeight.price (S.law n) (exponent γ n))
      3 (S.path n s) ≤ K * (1 + info (S.path n s)) := by
    intro s hs
    have hp := Fisher.VelocityWeight.price_pos (S.law n) (exponent γ n)
    have hr := price_bound S n
    have hz := hp.trans_le hr
    have hi := information_nonnegative (S.path n s)
    have hj := information_nonnegative f
    have hm' := Relaxation.moment_nonneg (hu.slice _ hs).density 4
    have hq := info_nonneg (S.path n s)
    have hf := S.information n hs.1
    have hy := hm n s hs.1
    unfold charge K
    gcongr
  simpa only [S.initial] using hw.exponential hu hb (S.kinetic n) hc (right_mem_Icc.mpr ht)

theorem weighted_info (S : Scheme b γ f) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T, info (S.path n t) ≤ B := by
  obtain ⟨K,hK,h⟩ := growth S
  have hi := info_nonneg f
  refine ⟨(1+info f)*exp (K*T),by positivity,fun n t ht => ?_⟩
  refine (le_add_of_nonneg_left zero_le_one).trans ((h n t ht.1).trans ?_)
  gcongr
  exact ht.2

end WeightedLimit
end Continuation.Viscosity
end FengWangKac.Boltzmann
