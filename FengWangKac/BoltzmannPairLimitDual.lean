import FengWangKac.BoltzmannCompactChaosTransfer

/-! # The bounded dual tests for the collision cost -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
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
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

section Generic
variable {E : Type*} [MeasurableSpace E] {ρ : Measure E}
variable {A : Jump ρ} {y z : E → ℝ} {h : E × Direction → ℝ}

def reward (A : Jump ρ) (h : E × Direction → ℝ) (x : E × Direction) :=
  h x - (exp (h (A.flip x)) - 1)

def payoff (A : Jump ρ) (h : E × Direction → ℝ) (y : E → ℝ) (x : E × Direction) :=
  y x.1 * h x - y (A.target x) * (exp (h x) - 1)

theorem exp_bound (hM : |s| ≤ M) : |exp s - 1| ≤ exp M + 1 := by
  have he := exp_le_exp.mpr ((le_abs_self _).trans hM)
  exact abs_le.mpr ⟨by linarith [exp_pos s,exp_pos M],by linarith⟩

theorem right_int (hy : Integrable y ρ) (hm : Measurable z) (hb : ∀ x, |z x| ≤ M) :
    Integrable (fun x => y x * z x) ρ := by
  simpa only [mul_comm] using hy.bdd_mul hm.aestronglyMeasurable ⟨M,hb⟩

theorem payoff_int [SFinite ρ] (hk : A.Bounded K) (hy : Integrable y ρ)
    (hm : Measurable h) (hb : ∀ x, |h x| ≤ M) : Integrable (payoff A h y) A.law :=
  (right_int (hk.source hy) hm hb).sub
    (right_int (hk.target hy) (hm.exp.sub measurable_const) (fun x => exp_bound (hb x)))

theorem reward_eq [SFinite ρ] (hk : A.Bounded K) (hy : Integrable y ρ)
    (hm : Measurable h) (hb : ∀ x, |h x| ≤ M) :
    (∫ x, payoff A h y x ∂A.law) = ∫ x, y x.1 * reward A h x ∂A.law := by
  have h₁ := right_int (hk.source hy) hm hb
  have h₂ := right_int (hk.target hy) (hm.exp.sub measurable_const) (fun x => exp_bound (hb x))
  have h₃ := A.balanced.integrable_comp_of_integrable h₂
  have he := A.balanced.integral_comp' (fun x => y (A.target x) * (exp (h x) - 1))
  simp only [Function.comp_def,Jump.target_flip] at h₃ he
  unfold payoff reward
  simp_rw [mul_sub (y _) (h _)]
  rw [integral_sub h₁ h₂,integral_sub h₁ h₃,he]

theorem payoff_le (hi : A.FiniteTerms y z) (hy : ∀ᵐ x ∂ρ, 0 ≤ y x)
    (hz : ∀ x, 0 < z x) (he : ∀ x, z (A.target x) = z x.1)
    (h : E × Direction → ℝ) :
    ∀ᵐ x ∂A.law, payoff A h y x ≤ A.costFlux y z x := by
  filter_upwards [hi.support,A.ae_first hy,A.ae_target hy] with x hs hx hy'
  simp only [payoff,Jump.costFlux,likelihood,he]
  by_cases hp : 0 < y (A.target x)
  · have hh := mul_le_mul_of_nonneg_left (ell_young (div_nonneg hx (hz x.1).le)
      (div_pos hp (hz x.1)) (h x)) (hz x.1).le
    rwa [mul_sub,← mul_assoc,mul_div_cancel₀ _ (hz x.1).ne',
      ← mul_assoc,mul_div_cancel₀ _ (hz x.1).ne'] at hh
  have h₁ := hx.antisymm' (le_of_not_gt (mt hs hp))
  simp [h₁,le_antisymm (le_of_not_gt hp) hy',ell]

end Generic

end Continuation.PairLimit
end FengWangKac.Boltzmann
