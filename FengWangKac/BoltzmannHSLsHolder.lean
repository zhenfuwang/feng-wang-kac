import FengWangKac.BoltzmannHSLsOrbit

/-! # A uniform time Hölder estimate with exponent one minus the angular singularity -/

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

def holderConstant (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (D ν : ℝ) :=
  |timePrice b γ f| * angularConstant D ν

theorem holder_nonneg (hD : 0 < D) (hν : ν₀ ∈ Ioo (0:ℝ) 1) :
    0 ≤ holderConstant b γ f D ν₀ :=
  mul_nonneg (abs_nonneg _) (angularConstant_pos hD hν).le

variable {S : Scheme b γ f} (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
  (hν : ν₀ < 1)
include h hb hν

theorem gap_after (hs : 0 ≤ s) (ht : s < t) :
    StrongLimit.gap b γ (u t) (u s) ≤ holderConstant b γ f D ν₀ * |t-s|^(1-ν₀) := by
  have hr := abs_pos.mpr (sub_pos.mpr ht).ne'
  rw [holderConstant,mul_assoc]
  exact (gap_time h hs ht).trans (mul_le_mul (le_abs_self _) (power hb hν hr)
    (S.base.modulus_nonneg hr.le) (abs_nonneg _))

theorem gap_holder (ht : 0 ≤ t) (hs : 0 ≤ s) :
    StrongLimit.gap b γ (u t) (u s) ≤ holderConstant b γ f D ν₀ * |t-s|^(1-ν₀) := by
  rcases lt_trichotomy s t with hst|hst|hst
  · exact gap_after h hb hν hs hst
  · subst t
    simp [StrongLimit.gap,Real.zero_rpow (sub_pos.mpr hν).ne']
  have he : StrongLimit.gap b γ (u t) (u s) = StrongLimit.gap b γ (u s) (u t) :=
    integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)
  rw [he,abs_sub_comm]
  exact gap_after h hb hν ht hst

theorem flux_holder (ht : 0 ≤ t) (hs : 0 ≤ s) :
    velocityL1 (flux b γ (u t)) (flux b γ (u s)) ≤ holderConstant b γ f D ν₀ * |t-s|^(1-ν₀) :=
  (StrongLimit.flux_le (h.difference_integrable ht) (h.difference_integrable hs)).trans
    (gap_holder h hb hν ht hs)

theorem derivative_holder (ht : 0 ≤ t) (hs : 0 ≤ s) :
    dist (derivWithin (fun r => embed (u r)) (Ici 0) t)
      (derivWithin (fun r => embed (u r)) (Ici 0) s) ≤
      holderConstant b γ f D ν₀ * |t-s|^(1-ν₀) := by
  rw [(StrongLimit.derivative h ht).derivWithin (uniqueDiffOn_Ici _ t ht),
    (StrongLimit.derivative h hs).derivWithin (uniqueDiffOn_Ici _ s hs),
    dist_embed (flux_integrable (h.difference_integrable ht))
      (flux_integrable (h.difference_integrable hs))]
  exact flux_holder h hb hν ht hs

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
