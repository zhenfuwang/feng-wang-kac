import FengWangKac.BoltzmannHSLsTrajectories

/-! # A modulus for the angular increments of the limiting density -/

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

def base (γ B : ℝ) := 1 + (scale γ + (scale γ * (B+B) + scale γ * B))

def constant (γ B I : ℝ) := max (4 * Fisher.Temporal.cost γ B I) (4 * base γ B)

theorem constant_nonneg (hB : 0 ≤ B) (γ I : ℝ) : 0 ≤ constant γ B I := by
  have hn := scale_nonneg γ
  refine le_trans ?_ (le_max_right _ _)
  unfold base
  positivity

theorem cost_estimate (hr : 0 < r) (hr' : r ≤ 1) (hD : D ≤ r^2) (γ B : ℝ) :
    cost γ B r D ≤ base γ B * r := by
  have hn := scale_nonneg γ
  have hk : r⁻¹ * (scale γ * D) ≤ scale γ * r := by
    apply (inv_mul_le_iff₀ hr).mpr
    exact (mul_le_mul_of_nonneg_left hD hn).trans_eq (by ring)
  have hh := hD.trans (sq_le hr.le hr')
  unfold cost base
  linarith only [hh,hk]

end Modulus

namespace Scheme.Limit
variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem angular_distance (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 < r) (hr' : r ≤ 1)
    (hd : velocityL1 (u t) (u s) ≤ r^2) {θ : ℝ} (hθ : 0 ≤ θ) :
    Expected ((spinLaw γ).prod volume)
      (fun z => |orbitChange θ (u t) z - orbitChange θ (u s) z|)
      (Modulus.constant γ (Fisher.cubicCap f) (Fisher.information f) * min θ r) := by
  have hi := Modulus.orbit_distance S.soft hr (h.density t ht) (h.density s hs)
    (h.cubic ht) (h.cubic hs) θ
  refine ⟨hi.integrable,?_⟩
  rcases le_total θ r with hh|hh
  · rw [min_eq_left hh]
    have hu := (h.orbit_variation ht θ).add (h.orbit_variation hs θ)
    rw [abs_of_nonneg hθ] at hu
    refine le_trans ((integral_mono hi.integrable hu.integrable
      (fun _ => abs_sub _ _)).trans hu.le) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hθ)
    exact le_of_eq (by ring)
  rw [min_eq_right hh]
  refine hi.le.trans ?_
  have hn := Modulus.cost_estimate hr hr' hd γ (Fisher.cubicCap f)
  refine le_trans (mul_le_mul_of_nonneg_left hn (by norm_num)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
