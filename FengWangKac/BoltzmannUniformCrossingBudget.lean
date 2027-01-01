import FengWangKac.BoltzmannUniformCrossingWeights

/-! # A common bound on the integral of weighted Fisher dissipation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace UniformCrossing
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}

open Fisher Fisher.PowerWeight
open Fisher.Weighted (radialPrice reduced reduced_soft)

theorem weighted_budget (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀)
    (hν : ν₀ < 1) (hI : 0 < I) (ht₀ : 0 < t₀) (j : ℕ) (N : ℝ) :
    ∃ P > (0:ℝ), ∃ G > (0:ℝ), ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ t₀ → info j (u 0) ≤ I →
      moment (2*(2*(j+1)+6)) (u 0) ≤ N →
      (∀ t ∈ Icc 0 T, info j (u t) ≤ P) ∧
      (∫ s in (0:ℝ)..T, 1+Retained.diss j b γ (u s)) ≤ G := by
  obtain ⟨M,hM,hm⟩ := Uniform.moments hb h₀ (2*(j+1)) I N
  let K := PowerWeight.price j b γ₀ * (1+I)^3 * (1+M)^3
  have hk := PowerWeight.price_pos j b γ₀
  have hK : 0 < K := by unfold K; positivity
  let P := (1+I)*exp ((K+1)*t₀)
  have hP : 0 < P := by unfold P; positivity
  refine ⟨P,hP,t₀+4*(I+2*K*(1+P)*t₀),by positivity,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu ht hi hn
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have hI' := (information_le hu.initial j).trans hi
  have hc (s) (hs : s ∈ Icc 0 T) :
      PowerWeight.charge j (PowerWeight.price j b γ) 3 (u s) ≤ K*(1+info j (u s)) := by
    have hp := PowerWeight.price_pos j b γ
    have hr := price_le b j h₀ hsoft hγ.1
    have hf := Weighted.information_nonnegative (u s)
    have hm' := Relaxation.moment_nonneg (hu.slice _ hs).density (2*(j+1))
    have hq := info_nonneg j (u s)
    have hy := hm hγ hg hd hu hI' hn s hs
    have hv := (Fisher.regular_antitone hu hb hsoft hg hd (left_mem_Icc.mpr hu.time)
      hs hs.1).trans hI'
    unfold PowerWeight.charge K
    gcongr
  have hu' (s) (hs : s ∈ Icc 0 T) : info j (u s) ≤ P := by
    have hw := PowerWeight.production j hsoft hb hν hg hd
    refine (le_add_of_nonneg_left zero_le_one).trans ((hw.exponential hu hb hsoft hc hs).trans ?_)
    have := info_nonneg j (u 0)
    unfold P
    gcongr
    exact hs.2.trans ht
  refine ⟨hu',?_⟩
  have hf (s) (hs : s ∈ Icc 0 T) :
      PowerWeight.charge j (2*PowerWeight.price j b γ) 3 (u s) ≤ 2*K*(1+P) := by
    have hx := hc s hs
    unfold PowerWeight.charge at *
    linarith only [hx,mul_le_mul_of_nonneg_left (hu' s hs) hK.le]
  have hy := Retained.integrated j hu hb hsoft hν hg hd hf (right_mem_Icc.mpr hu.time)
  have hv := Retained.diss_continuous j hu hb.folded hsoft
  rw [intervalIntegral.integral_add intervalIntegrable_const (hv.intervalIntegrable_of_Icc hu.time),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  linarith only [hy,hi,ht,info_nonneg j (u T),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*K*(1+P))]

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
