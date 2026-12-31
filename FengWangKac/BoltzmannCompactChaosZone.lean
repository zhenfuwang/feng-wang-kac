import FengWangKac.BoltzmannCompactChaosBound
import FengWangKac.BoltzmannHSLnDistance
import FengWangKac.BoltzmannSpreadFloor

/-! # A common spreading estimate for every viscosity approximation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.CompactChaos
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

open Spread Decay
variable {η : ℝ} {j : ℕ}

def price (P : Scheme b γ f) :=
  basePrice b (Fisher.cubicCap f) + basePrice P.extra (Fisher.cubicCap f)

theorem cap_nonneg (P : Scheme b γ f) : 0 ≤ Fisher.cubicCap f := by
  obtain ⟨_,_,_,_,_,hf⟩ := P.slice 0 (le_refl 0)
  exact cubic_nonneg (background hf) (P.cubic 0 (le_refl 0))

theorem price_pos (P : Scheme b γ f) : 0 ≤ price P :=
  add_nonneg (basePrice_nonneg _ (cap_nonneg P)) (basePrice_nonneg _ (cap_nonneg P))

theorem price_le (P : Scheme b γ f) (n : ℕ) :
    basePrice (P.law n) (Fisher.cubicCap f) ≤ price P := by
  unfold price basePrice
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (P.angle_bound n)
    (mul_nonneg (by norm_num) (Spread.moment_nonneg (cap_nonneg P)))

theorem zone_lower (P : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (n : ℕ) (hη : 0 < η) (he : η ≤ 1/4) :
    angleMeasure (P.law n) (zone η) ≠ ⊤ ∧
      angularDensity l ν₀ * η ≤ (angleMeasure (P.law n)).real (zone η) := by
  obtain ⟨_,_,_,_,hp,_⟩ := P.angular n
  have ht := (zone_measure hp hη he).1
  refine ⟨ht,(zone_measure hb hη he).2.trans (ENNReal.toReal_mono ht ?_)⟩
  rw [(P.adds n).angle (P.range n).1.le, Measure.add_apply]
  exact le_self_add

theorem barrier (P : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) (n : ℕ)
    (hs : 1 ≤ s) (hR : 1 ≤ R)
    (hm : 0 ≤ m) (hδ : 0 < δ) (hη : 0 < η) (he : η ≤ 1/4) (hr : 0 ≤ r)
    (hcost : m/δ + price P*m < angularDensity l ν₀ * η * r / 4)
    (hg : ∀ t, s ≤ t → ∀ v, ‖v‖ < R → ∀ d ∈ Icc 0 m,
      Gain (exponent γ n) (P.path n t) v d η r)
    (ht : s+δ ≤ t) (v : Velocity) : m * Spread.cap R v ≤ P.path n t v := by
  suffices h : Force (P.law n) (exponent γ n) (P.path n) s R m (m/δ) from
    h.lasting (P.regular n) (P.first_law n).folded (P.kinetic n) (by linarith) hR hm hδ ht v
  intro x hx w hw d hd hc
  have ht' := zero_le_one.trans (hs.trans hx)
  obtain ⟨_,_,_,_,_,hf⟩ := P.slice n ht'
  have ho := hc.collision_zone hf (P.first_law n).folded (P.kinetic n) (P.cubic n ht')
    (zone_lower P hb n hη he) hr (hg x hx w hw d hd)
  have hh := mul_le_mul (price_le P n) hd.2 hd.1 (price_pos P)
  linarith only [hcost,ho,hh]

end Continuation.CompactChaos
end FengWangKac.Boltzmann
