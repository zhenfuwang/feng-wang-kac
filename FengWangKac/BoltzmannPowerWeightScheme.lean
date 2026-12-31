import FengWangKac.BoltzmannPowerWeightWork

/-! # Common propagation along the regularizing sequence at every even order -/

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
namespace PolynomialLimit

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}
variable (j₀ : ℕ)

def kernelCap (S : Scheme b γ f) :=
  (2*factor j₀/36)*WeightedLimit.kernelCap S

theorem price_bound (S : Scheme b γ f) (n : ℕ) :
    PowerWeight.price j₀ (S.law n) (exponent γ n) ≤ kernelCap j₀ S := by
  have := factor_pos j₀
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (WeightedLimit.price_bound S n)
    (by positivity : 0 ≤ 2*factor j₀/36))
  unfold PowerWeight.price VelocityWeight.price
  ring

theorem growth (S : Scheme b γ f) :
    ∃ B > (0:ℝ), ∀ n, ∀ t ≥ 0,
      1 + info j₀ (S.path n t) ≤ (1 + info j₀ f) * exp (B*t) := by
  obtain ⟨M,hM,hm⟩ := S.moments (2*(j₀+1))
  let K := kernelCap j₀ S * (1 + Fisher.information f)^3 * (1 + M)^3
  have hK : 0 < K := by
    have := (PowerWeight.price_pos j₀ _ _).trans_le (price_bound j₀ S 0)
    have := Weighted.information_nonnegative f
    unfold K
    positivity
  refine ⟨K+1,by positivity,?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht
  obtain ⟨_,_,_,_,hb,hν⟩ := S.angular n
  have hw := PowerWeight.production j₀ (S.kinetic n) hb hν (S.gap n) (Scheme.square γ n)
  have hc : ∀ s ∈ Icc 0 t, PowerWeight.charge j₀ (PowerWeight.price j₀ (S.law n) (exponent γ n))
      3 (S.path n s) ≤ K * (1 + info j₀ (S.path n s)) := by
    intro s hs
    have hp := PowerWeight.price_pos j₀ (S.law n) (exponent γ n)
    have hr := price_bound j₀ S n
    have hz := hp.trans_le hr
    have hi := Weighted.information_nonnegative (S.path n s)
    have hj := Weighted.information_nonnegative f
    have hm' := Relaxation.moment_nonneg (hu.slice _ hs).density (2*(j₀+1))
    have hq := info_nonneg j₀ (S.path n s)
    have hf := S.information n hs.1
    have hy := hm n s hs.1
    unfold PowerWeight.charge K
    gcongr
  simpa only [S.initial] using hw.exponential hu hb (S.kinetic n) hc (right_mem_Icc.mpr ht)

theorem weighted_info (S : Scheme b γ f) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T, info j₀ (S.path n t) ≤ B := by
  obtain ⟨K,hK,h⟩ := growth j₀ S
  have hi := info_nonneg j₀ f
  refine ⟨(1+info j₀ f)*exp (K*T),by positivity,fun n t ht => ?_⟩
  refine (le_add_of_nonneg_left zero_le_one).trans ((h n t ht.1).trans ?_)
  gcongr
  exact ht.2

end PolynomialLimit
end Continuation.Viscosity
end FengWangKac.Boltzmann
