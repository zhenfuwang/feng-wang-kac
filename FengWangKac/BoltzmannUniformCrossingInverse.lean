import FengWangKac.BoltzmannUniformCrossingDrift

/-! # Time-integrated control with constants uniform up to the critical line -/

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

open Fisher.PowerWeight
open Peaks Appendix.Regularized
open Fisher.LocalCap.Nested.Endpoint.Polynomial

/-- The coefficient of the error is linear in the excess exponent.
The polynomial order can be chosen before the terminal time and the high moment. -/
theorem inverse_separate (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀)
    (hν : ν₀ < 1) (hI : 0 < I) :
    ∃ j : ℕ, ∀ J > (0:ℝ), ∀ N t₀ : ℝ, 0 < t₀ → ∃ G > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ t₀ → γ+ν₀ < -2 →
      Fisher.information (u 0) ≤ I → info j (u 0) ≤ J → moment 2 (u 0) ≤ I → moment (2*(2*(j+1)+6)) (u 0) ≤ N →
      height (u 0)^(-order γ ν₀) ≤ height (u T)^(-order γ ν₀) + order γ ν₀ * G := by
  obtain ⟨n,hn⟩ := endpoint 0 hb hν I (cube I)
  let j := n+21
  refine ⟨j,fun J hJ N t₀ ht₀ => ?_⟩
  obtain ⟨P,hP,_,_,h₁⟩ := weighted_budget hb h₀ hν hJ ht₀ n N
  obtain ⟨_,_,B,hB,h₂⟩ := weighted_budget hb h₀ hν hJ ht₀ 21 N
  obtain ⟨R,hR,hr⟩ := hn P hP I hI
  have hG := coefficient_pos b γ₀ hR
  refine ⟨coefficient b γ₀ R * B,by positivity,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu ht hc hw hi he hm
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have hi' {i} (hx : i ≤ j) := (info_order hu.initial hx).trans hi
  have hm' {i} (hx : i ≤ j) : moment (2*(2*(i+1)+6)) (u 0) ≤ N :=
    reduce hu.initial (by omega) hm
  have h₃ := (h₁ hγ hg hd hu ht (hi' (by unfold j; omega)) (hm' (by unfold j; omega))).1
  have h₄ := (h₂ hγ hg hd hu ht (hi' (by unfold j; omega)) (hm' (by unfold j; omega))).2
  have hp := order_pos hc hν
  have hj := Retained.diss_continuous 21 hu hb.folded hsoft
  have hd' (t) (ht' : t ∈ Icc 0 T) (v) (hv : ∀ w, u t w ≤ u t v) :
      softQ b γ (u t) v ≤ coefficient b γ₀ R * (1 + Retained.diss 21 b γ (u t)) *
        (u t v)^(1+order γ ν₀) - (u t v)^(1+order γ ν₀) := by
    have hf := hu.slice t ht'
    have hz : moment 2 (u t) ≤ I := (energy_conserved hf hu.initial
      (LongTime.moments hu hb.folded hsoft ht')).le.trans he
    have h₅ := (Fisher.regular_antitone hu hb hsoft hg hd (left_mem_Icc.mpr hu.time)
      ht' ht'.1).trans hw
    have h₆ := (Fisher.regular_cubic hu hb hsoft hg hd ht').trans (Uniform.cubic_cap hw)
    exact kinetic hb hν h₀ hsoft hγ.1 hc hf hv (Retained.diss_nonneg 21 b γ hf.density)
      (hr hsoft hf ⟨Relaxation.weight_int hf (by decide),hz⟩ h₆ h₅ (h₃ t ht')
        ⟨Relaxation.weight_int hf (by decide),(Uniform.moment_le hf
          (by decide : 0 < 2) (by decide)).trans hz⟩ v).2
  have hq := SharpPeak.compare hu hb.folded hsoft hp hj hd'
  simp only [sub_self,Real.rpow_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    mul_one] at hq
  linarith only [hq,mul_le_mul_of_nonneg_left h₄ (mul_pos hp hG).le,
    mul_nonneg (half_pos hp).le hu.time]

theorem inverse (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀)
    (hν : ν₀ < 1) (hI : 0 < I) :
    ∃ j : ℕ, ∀ N t₀ : ℝ, 0 < t₀ → ∃ G > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ t₀ → γ+ν₀ < -2 →
      info j (u 0) ≤ I → moment 2 (u 0) ≤ I → moment (2*(2*(j+1)+6)) (u 0) ≤ N →
      height (u 0)^(-order γ ν₀) ≤ height (u T)^(-order γ ν₀) + order γ ν₀ * G := by
  obtain ⟨j,hj⟩ := inverse_separate hb h₀ hν hI
  refine ⟨j,fun N t₀ ht₀ => ?_⟩
  obtain ⟨G,hG,h⟩ := hj I hI N t₀ ht₀
  refine ⟨G,hG,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu ht hc hi
  exact h hγ hg hd hu ht hc ((information_le hu.initial j).trans hi) hi

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
