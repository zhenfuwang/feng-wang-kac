import FengWangKac.BoltzmannSquareTubeSpeed

/-! # Testing a square-integrable fluctuation on a small set -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

variable {π₀ : Measure Pair} {E : Set Pair} {H : Pair → ℝ}

theorem small_set [IsFiniteMeasure π₀] (h : Expected π₀ (fun p => H p ^ 2) (K^2))
    (hi : Integrable H π₀) (hK : 0 < K) (hA : 0 < A) (he : π₀.real E ≤ A^2) :
    (∫ p in E, H p ∂π₀) ≤ A*K := by
  have hc : Integrable (fun _ : Pair => K^2) (π₀.restrict E) := integrable_const _
  have h₁ := (hi.integrableOn (s := E)).const_mul (2*A*K)
  have h₂ := (h.integrable.integrableOn (s := E)).const_mul (A^2)
  have hh : (∫ p in E, (2*A*K) * H p ∂π₀) ≤
      ∫ p in E, A^2 * (H p)^2 + K^2 ∂π₀ := by
    refine integral_mono h₁ (h₂.add hc) fun p => ?_
    change 2*A*K * H p ≤ A^2 * (H p)^2 + K^2
    linarith only [sq_nonneg (A*H p-K)]
  rw [integral_const_mul, integral_add h₂ hc,integral_const_mul,setIntegral_const,smul_eq_mul] at hh
  have hu := (setIntegral_le_integral h.integrable (ae_of_all _ fun p => sq_nonneg (H p))
    (s := E)).trans h.le
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*A*K)).mp
  linarith only [hh,mul_le_mul_of_nonneg_left hu (sq_nonneg A),
    mul_le_mul_of_nonneg_right he (sq_nonneg K)]

theorem square_test (hf : PositiveDensity f) (hm : Measurable f) (hK : 0 < K)
    (hk : SquareAt W f K) (hA : 0 < A)
    (hE : MeasurableSet E) (hu : ((velocityLaw f).prod (velocityLaw f)).real E ≤ A^2) :
    (∫ p in E, product f f p * centered W f p) ≤ A*K := by
  haveI := (plain hf).probability
  have hi : Integrable (centered W f) ((velocityLaw f).prod (velocityLaw f)) :=
    (hk.mem hf hm).integrable (by norm_num)
  have hh := small_set hk hi hK hA hu
  rw [← integral_indicator hE,law_pair_integral hf.integrable hf.integrable
    (plain hf).nonneg (plain hf).nonneg] at hh
  rw [← integral_indicator hE]
  simpa only [← indicator_mul_right] using hh

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
