import FengWangKac.BoltzmannBackwardFlux
import FengWangKac.BoltzmannBackwardDual
import FengWangKac.BoltzmannHSUqPositive
import FengWangKac.BoltzmannCompactChaosZone
import FengWangKac.BoltzmannAppendixFloor

/-! # One-sided propagation in time for each localized velocity average -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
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
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}

def frequency (b : Angular) (γ δ : ℝ) (f : Velocity → ℝ) :=
  angleMoment b δ * cost γ δ (Fisher.cubicCap f)

theorem frequency_nonneg (P : Scheme b γ f) (δ : ℝ) : 0 ≤ frequency b γ δ f :=
  mul_nonneg (angleMoment_nonneg b δ) (cost_nonneg (CompactChaos.cap_nonneg P) γ δ)

theorem monotone_weight (hP : P.Limit φ u) (hb : PowerAngles b β ν₀ θ l D)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ) (ξ : Velocity) (hr : 0 < r) :
    MonotoneOn (fun s => exp ((r⁻¹)^δ * frequency b γ δ f * s) *
      average (version P φ s) ξ r) (Icc 0 T) := by
  let c := (r⁻¹)^δ * frequency b γ δ f
  let J := fun t => average (Viscosity.flux b γ (version P φ t)) ξ r
  let H := fun t => average (version P φ t) ξ r
  have hv := version_limit hP
  have he (t) (ht : t ∈ Icc (0:ℝ) T) :
      HasDerivWithinAt (fun t => exp (c*t) * H t) (exp (c*t) * (c * H t + J t)) (Icc 0 T) t :=
    Regularized.exponential_derivative c ((derivative hv ht.1 ξ hr).mono (fun _ h => h.1))
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => exp (c*t) * (c * H t + J t)) (convex_Icc _ _)
    (fun t ht => (he t ht).continuousWithinAt)
    (fun t ht => (he t (interior_subset ht)).mono interior_subset) ?_
  intro t ht
  have ht' : 0 ≤ t := (interior_subset ht : t ∈ Icc (0:ℝ) T).1
  have hi := lower hb P.soft hd hu ha (version_density hP ht') (hv.density t ht').measurable
    (hv.cubic ht') (hv.difference_integrable ht') ξ hr
  refine mul_nonneg (exp_pos _).le (neg_le_iff_add_nonneg.mp ?_)
  rw [neg_le]
  change -(c * H t) ≤ J t
  unfold c frequency
  rw [← mul_assoc]
  exact hi

theorem propagate (hP : P.Limit φ u) (hb : PowerAngles b β ν₀ θ l D)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ) (ξ : Velocity) (hr : 0 < r)
    (hs : 0 ≤ s) (ht : s ≤ T) :
    average (version P φ s) ξ r ≤
      exp ((r⁻¹)^δ * frequency b γ δ f * (T-s)) * average (version P φ T) ξ r := by
  have hm := monotone_weight (T := T) hP hb hd hu ha ξ hr
    (show s ∈ Icc (0:ℝ) T from ⟨hs,ht⟩) (right_mem_Icc.mpr (hs.trans ht)) ht
  rw [mul_sub,exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact hm

end Continuation.Backward
end FengWangKac.Boltzmann
