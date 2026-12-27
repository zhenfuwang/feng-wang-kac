import FengWangKac.BoltzmannMatchingCarre
import FengWangKac.BoltzmannMatchingRare
import FengWangKac.BoltzmannDissipationCS

/-! # The integrated small-collision error in the creation of disjoint pairs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Matching

theorem Remote.carre_expectation (hr : Remote H₁ A₁) (hm : MeasurableSet A₁)
    (hE : Symmetric A₁) (hD : MeasurableSet H₁) (hc : TestBound kernelPair B)
    (hR : 1 ≤ R) (hn : 2 ≤ n) (hγ : VerySoft γ) (hb : b.Folded)
    (hw : W.pair.Bounded K) (he : ∀ z, W z ≤ full b γ z) (hs : SmallChanges W)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) :
    expectation F (carreMean W (observable R A₁)) ≤
      stepCap B b*R^4 * expectation F (sampleMean (mark H₁)) := by
  have hj := (carre_pairing hw hi (observable_meas hm R).aestronglyMeasurable
    (observable_norm hm R)).1
  have hk := (sampleMean_int (mark_integrable hi hD)).const_mul (stepCap B b*R^4)
  unfold expectation
  rw [← integral_const_mul]
  refine integral_mono_ae hj hk ?_
  filter_upwards [hp] with V hv
  rw [mul_left_comm (stepCap B b*R^4)]
  exact mul_le_mul_of_nonneg_left (hr.carre hm hE hc hR hn hγ hb he hs V) hv

def smallCost (B C a L : ℝ) (b : Angular) :=
  2*√(shortConstant C a L b.betaTwo * stepCap B b * rareCost C a L b)

theorem Remote.small_drift (hr : Remote H₁ A₁) (hm : MeasurableSet A₁)
    (hE : Symmetric A₁) (hD : MeasurableSet H₁) (hc : TestBound kernelPair B)
    (hR : 1 ≤ R) (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hγ : VerySoft γ) (hb : b.Folded) (he : ∀ z, W z ≤ full b γ z)
    (hw' : W'.pair.Bounded D) (hd : ∀ z, W' z ≤ W z) (hs : SmallChanges W')
    (ht : t ∈ Icc 0 1) (hmass : (∫ v in H₁, f v) ≤ t) :
    |(n:ℝ)⁻¹ * ∫ r in (0:ℝ)..t, expectation (hf.datum.boundedFlow hn hw r)
      (master W' (observable R A₁))| ≤ smallCost B C a L b*R^2*t*√t := by
  let X := hf.datum.boundedFlow hn hw
  have hj := hf.datum.carre_time hn hw hw' ht.1 (observable_meas hm R).aestronglyMeasurable
    (observable_norm hm R)
  have hu : (∫ r in (0:ℝ)..t, expectation (X r) (carreMean W' (observable R A₁))) ≤
      stepCap B b*R^4 * (rareCost C a L b*t)*t := by
    refine le_trans (b := ∫ _ in (0:ℝ)..t, stepCap B b*R^4 * (rareCost C a L b*t))
      (intervalIntegral.integral_mono_on ht.1 hj intervalIntegrable_const ?_) ?_
    · intro s hst
      have hX := hf.datum.bounded_law hn hw hst.1
      refine (hr.carre_expectation hm hE hD hc hR hn hγ hb hw'
        (fun z => (hd z).trans (he z)) hs hX.integrable (hX.bounds.mono fun _ hv => hv.1)).trans ?_
      exact mul_le_mul_of_nonneg_left (rare_short hf hn hw hγ hb he hD ht hst hmass)
        (mul_nonneg (stepCap_nonneg _ _) (by positivity))
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
  refine (hf.short_cs hn hw hγ hb he hw' hd (observable_meas hm R).aestronglyMeasurable
    (observable_norm hm R) ht hu).trans_eq ?_
  rw [show shortConstant C a L b.betaTwo * t * (stepCap B b*R^4 * (rareCost C a L b*t)*t) =
    (R^2*t)^2 * (t * (shortConstant C a L b.betaTwo * stepCap B b * rareCost C a L b)) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (sq_nonneg _) ht.1),
    Real.sqrt_mul ht.1,smallCost]
  ring

end Matching

end FengWangKac.Boltzmann
