import FengWangKac.BoltzmannCurvatureUniversal

/-! # A common intermediate estimate for the sphere inequalities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Fisher (Directions contrast iterated)
open Curvature

def price (g : Velocity → ℝ) : ℝ := 2 * mean (Curvature.energy g) pole equator

theorem price_nonneg (g : Velocity → ℝ) : 0 ≤ price g :=
  mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _)

private theorem projected_price (g : Velocity → ℝ) (e d : Direction) :
    mean (Curvature.projected g) e d = 2 * (price g * (1 - dot e d ^ 2)) := by
  have h := abs_le.mp (abs_dot e d)
  rw [← same_angle,projected_mean,sin_sq,cos_arccos h.1 h.2,price]
  ring

theorem at_separation (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) (e d : Direction) :
    (∫ U, contrast g (rotated (e,d) U) ∂uniformFrame) ≤ price g * (1 - dot e d ^ 2) ∧
      price g * (1 - dot e d ^ 2) ≤
        ∫ U, iterated g (rotated (e,d) U) ∂uniformFrame := by
  have hi := integral_mono (rotated_int (contrast_cont hg) (e,d))
    ((jump_int hg e d).const_mul 2) (fun U => contrast_bound g (rotate U e) (rotate U d))
  rw [integral_const_mul] at hi
  have hp (x y : Direction) :
      Integrable (fun U => Curvature.projected g (frameMap U x) (frameMap U y)) uniformFrame :=
    rotated_int (projected_cont hg) (x,y)
  have hh := integral_mono ((hp e d).add'' (hp d e))
    ((rotated_int (iterated_cont hg) (e,d)).const_mul 4)
    (fun U => iterated_bound g (rotate U e) (rotate U d))
  rw [integral_add (hp e d) (hp d e),integral_const_mul] at hh
  have hsym : mean (Curvature.projected g) e d = mean (Curvature.projected g) d e :=
    frame_integral ((unit_norm e).trans (unit_norm d).symm)
      ((unit_norm d).trans (unit_norm e).symm) (real_inner_comm _ _) _
  have h := jump_bound hg he (arccos (dot e d))
  rw [same_angle,same_angle] at h
  have hy := projected_price g e d
  unfold mean at h hsym hy
  constructor
  · linarith only [hi,h,hy]
  · linarith only [hh,hsym,hy]

end Continuation.Viscosity
end FengWangKac.Boltzmann
