import FengWangKac.BoltzmannHSUrPreceding
import FengWangKac.BoltzmannHSEwInterior

/-! # Global weak solutions classical off a compact exceptional set -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {κ Λ : ℝ} {E J₀ : Set ℝ}
variable {γ' : ℝ}
theorem interior_bounds (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) : InteriorBounds S :=
  fun _ _ _ ha hτ hT => interior S hb hν ha hτ hT

theorem smooth_version (H : Balance γ ν₀ σ κ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) : ClassicalOutside b γ (version S φ) :=
  (interior_bounds S hb H.angle.2).classical H hb h

theorem smooth_convergence (H : Balance γ ν₀ σ κ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hc : IsCompact E) (he : E ⊆ smoothTimes (version S φ)) :
    Strongly E (S.path ∘ φ) (version S φ) ∧
      Strongly E (rates S φ) (op b γ (version S φ) (version S φ)) :=
  (interior_bounds S hb H.angle.2).strong H hb h hc he

/-- One constant controls all regular approaches from the left to all
singular times of a given solution. -/
theorem necessary_peaks (H : Balance γ ν₀ σ κ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) :
    ∃ P > (0:ℝ), ∀ t ∈ singular u, ∀ s ∈ smoothTimes u, s < t →
      ∀ M > (0:ℝ), (∀ᵐ v, u s v ≤ M) → M^(γ+2) ≤ P*(t-s) := by
  obtain ⟨T,hT⟩ := (singular_bounds H hb h).1.bddAbove
  obtain ⟨P,hP,hp⟩ := (interior_bounds S hb H.angle.2).before H hb h
    (le_max_right T 0) (show 0 < -(γ+2) by linarith [S.below]) (by ring)
  rw [neg_neg] at hp
  exact ⟨P,hP,fun t ht => hp t ht ((hT ht).trans (le_max_left _ _))⟩

/-- Global existence, relaxation and partial regularity for the intermediate
supercritical range. The exceptional set is defined intrinsically by the
failure of a local essential velocity bound. The approximations converge
in every weighted spatial seminorm away from it. -/
theorem global_regular_parts (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) :
    ∃ (S : Scheme b γ f) (φ : ℕ → ℕ) (u : ℝ → Velocity → ℝ), S.Limit φ u ∧
      DissipativeSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      IsCompact (singular u) ∧ volume (singular u) = 0 ∧
      dimH (singular u) ≤ ENNReal.ofReal ((-2-γ-ν₀)/ν₀) ∧
      ClassicalOutside b γ u ∧
      ∀ E : Set ℝ, IsCompact E → E ⊆ smoothTimes u →
        Strongly E (S.path ∘ φ) u ∧ Strongly E (rates S φ) (op b γ u u) := by
  obtain ⟨σ,κ,H⟩ := Balance.make hγ hc he
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc.le
  obtain ⟨φ,u,h⟩ := S.limit_exists
  have hu := version_limit h
  obtain ⟨hk,hn,hD⟩ := singular_bounds H hb hu
  rw [show -2-γ-ν₀ = σ by linarith [H.sum]]
  exact ⟨S,φ,_,hu,hu.dissipative,hu.relaxes hb,hk,hn,hD,smooth_version H hb h,
    fun _ => smooth_convergence H hb h⟩

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
