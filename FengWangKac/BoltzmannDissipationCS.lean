import FengWangKac.BoltzmannBoundedTests
import Mathlib.Algebra.QuadraticDiscriminant

/-! # The integrated Cauchy–Schwarz inequality for a restricted collision generator -/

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

theorem drift_optimization (h : ∀ s : ℝ, s*x₁ ≤ D + s^2*R) :
    |x₁| ≤ 2*√(D*R) := by
  have hd : discrim R (-x₁) D ≤ 0 := discrim_le_zero fun s => by linarith only [h s]
  have hs : x₁^2 ≤ 4*(D*R) := by unfold discrim at hd; linarith only [hd]
  have hu := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]] at hu
  exact hu

namespace LogSlice

theorem subrate_drift (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hw' : W'.pair.Bounded D) (hd : ∀ z, W' z ≤ W z)
    (hm : AEStronglyMeasurable Φ volume) (hb : ∀ V, ‖Φ V‖ ≤ B)
    (ht : 0 ≤ t) (s : ℝ) :
    let X := hf.datum.boundedFlow hn hw
    s * ((n:ℝ)⁻¹ * ∫ r in (0:ℝ)..t, expectation (X r) (master W' Φ)) ≤
      (∫ r in (0:ℝ)..t, entropyLoss W (X r)) +
      s^2 * (∫ r in (0:ℝ)..t, expectation (X r) (carreMean W' Φ)) := by
  intro X
  have hi := hf.datum.master_time hn hw hw' ht hm hb
  have hj := (hf.thermal_balance hn hw ht).1
  have hk := hf.datum.carre_time hn hw hw' ht hm hb
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hj (hk.const_mul (s^2))]
  refine intervalIntegral.integral_mono_on ht ((hi.const_mul _).const_mul _)
    (hj.add (hk.const_mul (s^2))) ?_
  intro r hr
  exact (hf.barriers hn hw hr.1).subrate_drift hf.bounds
    (hf.datum.bounded_law hn hw hr.1).integrable hn hw hw' hd hm hb s

theorem dissipation_cs (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hw' : W'.pair.Bounded D) (hd : ∀ z, W' z ≤ W z)
    (hm : AEStronglyMeasurable Φ volume) (hb : ∀ V, ‖Φ V‖ ≤ B) (ht : 0 ≤ t) :
    let X := hf.datum.boundedFlow hn hw
    |(n:ℝ)⁻¹ * ∫ r in (0:ℝ)..t, expectation (X r) (master W' Φ)| ≤
      2*√((∫ r in (0:ℝ)..t, entropyLoss W (X r)) *
        (∫ r in (0:ℝ)..t, expectation (X r) (carreMean W' Φ))) :=
  drift_optimization (hf.subrate_drift hn hw hw' hd hm hb ht)

theorem short_cs (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hγ : VerySoft γ) (hb : b.Folded) (he : ∀ z, W z ≤ full b γ z)
    (hw' : W'.pair.Bounded D) (hd : ∀ z, W' z ≤ W z)
    (hm : AEStronglyMeasurable Φ volume) (hu : ∀ V, ‖Φ V‖ ≤ B)
    (ht : t ∈ Icc 0 1)
    (hr : (∫ r in (0:ℝ)..t, expectation (hf.datum.boundedFlow hn hw r) (carreMean W' Φ)) ≤ R) :
    |(n:ℝ)⁻¹ * ∫ r in (0:ℝ)..t, expectation (hf.datum.boundedFlow hn hw r) (master W' Φ)| ≤
      2*√(shortConstant C a L b.betaTwo * t * R) := by
  apply drift_optimization
  have hh := ((hf.datum.bounded_law hn hw ht.1).entropy_pair hf.density hf.bounds).entropy_nonneg
  intro s
  exact (hf.subrate_drift hn hw hw' hd hm hu ht.1 s).trans (add_le_add
    ((le_add_of_nonneg_left hh).trans (hf.short_entropy hn hw hγ hb he ht).2)
      (mul_le_mul_of_nonneg_left hr (sq_nonneg _)))

end LogSlice

end FengWangKac.Boltzmann
