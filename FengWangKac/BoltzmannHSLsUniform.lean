import FengWangKac.BoltzmannHSLsPower

/-! # Angle truncation at the square root of the L1 density gap -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus
open Appendix.ClassicalUpgrade (modulus)

theorem gap_angular {S : Scheme b γ f} (h : S.Limit φ u) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hr : 0 < r)
    (hθ : ∀ θ ≥ 0, StrongLimit.total γ θ (u t) (u s) ≤ K * min θ r) :
    StrongLimit.gap b γ (u t) (u s) ≤ K * modulus b r := by
  have hm := StrongLimit.total_meas γ (h.density t ht).measurable (h.density s hs).measurable
  have hi := (S.base.integrable hr.le).const_mul K
  have he : ∀ᵐ θ ∂angleMeasure b, ‖StrongLimit.total γ θ (u t) (u s)‖ ≤ K * min θ r := by
    filter_upwards [angleMeasure_range S.base.folded] with θ h
    rw [Real.norm_of_nonneg (StrongLimit.total_nn _ _ _ _)]
    exact hθ θ h.1.le
  rw [StrongLimit.gap_eq h ht hs,modulus,← integral_const_mul]
  exact integral_mono_ae (hi.mono' hm.aestronglyMeasurable he) hi
    (he.mono fun _ h => (le_abs_self _).trans h)

theorem gap_modulus {S : Scheme b γ f} (h : S.Limit φ u) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hr : 0 < r) (hr' : r ≤ 1) (hd : velocityL1 (u t) (u s) ≤ r^2) :
    StrongLimit.gap b γ (u t) (u s) ≤
      constant γ (Fisher.cubicCap f) (Fisher.information f) * modulus b r := by
  exact gap_angular h ht hs hr
    fun _ hθ => (h.angular_distance ht hs hr hr' hd hθ).le

theorem gap_power {S : Scheme b γ f} (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 < r) (hr' : r ≤ 1)
    (hd : velocityL1 (u t) (u s) ≤ r^2) :
    StrongLimit.gap b γ (u t) (u s) ≤
      constant γ (Fisher.cubicCap f) (Fisher.information f) *
        (angularConstant D ν₀ * r^(1-ν₀)) := by
  have hB : 0 ≤ Fisher.cubicCap f := (integral_nonneg fun v =>
    pow_nonneg ((h.density t ht).nonneg v) 3).trans (h.cubic ht).le
  exact (gap_modulus h ht hs hr hr' hd).trans (mul_le_mul_of_nonneg_left
    (power hb hν hr) (constant_nonneg hB _ _))

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
