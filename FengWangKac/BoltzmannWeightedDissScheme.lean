import FengWangKac.BoltzmannWeightedDissTime
import FengWangKac.BoltzmannPowerWeightScheme

/-! # Time integrals of every polynomial score loss along the viscosity scheme -/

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

def dissipation (S : Scheme b γ f) (n : ℕ) (t : ℝ) :=
  Retained.diss j₀ (S.law n) (exponent γ n) (S.path n t)

theorem dissipation_nonneg (S : Scheme b γ f) (n : ℕ) (ht : 0 ≤ t) :
    0 ≤ dissipation j₀ S n t := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht
  exact Retained.diss_nonneg j₀ _ _ (hu.slice _ (right_mem_Icc.mpr ht)).density

theorem dissipation_continuous (S : Scheme b γ f) (n : ℕ) (hT : 0 ≤ T) :
    ContinuousOn (dissipation j₀ S n) (Icc 0 T) := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T hT
  obtain ⟨_,_,_,_,hb,_⟩ := S.angular n
  exact Retained.diss_continuous j₀ hu hb.folded (S.kinetic n)

/-- On each finite time interval the bound is independent of the regularization
index and of the constants in the logarithmic bounds of the approximants. -/
theorem integrated (S : Scheme b γ f) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ n, (∫ s in (0:ℝ)..T, dissipation j₀ S n s) ≤ B := by
  obtain ⟨M,hM,hm⟩ := S.moments (2*(j₀+1))
  obtain ⟨P,hP,hp⟩ := weighted_info j₀ S T
  let K := (2*kernelCap j₀ S) * (1 + Fisher.information f)^3 * (1 + M)^3 * (1 + P)
  have hK : 0 < K := by
    have := (PowerWeight.price_pos j₀ _ _).trans_le (price_bound j₀ S 0)
    have := Weighted.information_nonnegative f
    unfold K
    positivity
  have h₀ := info_nonneg j₀ f
  refine ⟨4*(1 + info j₀ f + K*T),by positivity,?_⟩
  intro n
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T hT
  obtain ⟨_,_,_,_,hb,hν⟩ := S.angular n
  have hc : ∀ s ∈ Icc 0 T, PowerWeight.charge j₀
      (2*PowerWeight.price j₀ (S.law n) (exponent γ n)) 3 (S.path n s) ≤ K := by
    intro s hs
    have hk := PowerWeight.price_pos j₀ (S.law n) (exponent γ n)
    have hr := price_bound j₀ S n
    have hz := hk.trans_le hr
    have hi := Weighted.information_nonnegative (S.path n s)
    have hj := Weighted.information_nonnegative f
    have hm' := Relaxation.moment_nonneg (hu.slice _ hs).density (2*(j₀+1))
    have hq := info_nonneg j₀ (S.path n s)
    have hf := S.information n hs.1
    have hy := hm n s hs.1
    have hv := hp n s hs
    unfold PowerWeight.charge K
    gcongr
  have hh := Retained.integrated j₀ hu hb (S.kinetic n) hν (S.gap n)
    (Scheme.square γ n) hc (right_mem_Icc.mpr hT)
  rw [S.initial] at hh
  unfold dissipation
  linarith only [hh,info_nonneg j₀ (S.path n T)]

end PolynomialLimit
end Continuation.Viscosity
end FengWangKac.Boltzmann
