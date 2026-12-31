import FengWangKac.BoltzmannHSEbaBlend

/-! # Normalized oscillation at one spatial scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

def Flat (f : Velocity → ℝ) (X C R δ : ℝ) : Prop :=
  ∀ r ∈ Ioc 0 R, ∀ x : Velocity, ‖x‖ ≤ X → ∀ y : Velocity, ‖y‖ ≤ X → ‖x-y‖ ≤ r →
    |mean r f x - mean r f y| ≤ C*r^δ

theorem Oscillation.flat (ho : Oscillation f X C R δ) (hc : 0 ≤ C) :
    Flat f X (C/unitArea) R δ := by
  intro r hr x hx y hy hd
  have hp := hr.1
  have ha := unitArea_pos
  rw [mean,mean,← sub_div,abs_div,abs_of_pos (area_pos hp)]
  refine le_trans (div_le_div₀ (by positivity) (ho r hr x hx y hy hd)
    (by positivity) (area_lower hp)) ?_
  rw [Real.rpow_add hp,show r^(3:ℝ) = r^3 by norm_num]
  exact le_of_eq (by field_simp)

theorem Flat.twice (ho : Flat f (X+2) C R δ) (hr : r ∈ Ioc 0 R) (hu : r ≤ 1)
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ 2*r) :
    |mean r f (x+y) - mean r f x| ≤ 2*C*r^δ := by
  let z := (1/2 : ℝ) • y
  have hz : ‖z‖ ≤ r := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/2)]
    linarith
  have he : x+y-(x+z) = z := by unfold z; module
  have hxz : ‖x+z‖ ≤ X+2 := by linarith [norm_add_le x z]
  have hxy : ‖x+y‖ ≤ X+2 := by linarith [norm_add_le x y]
  have h₁ := ho _ hr _ hxy _ hxz (by rwa [he])
  have h₂ := ho _ hr _ hxz x (by linarith) (by rwa [add_sub_cancel_left])
  exact (abs_sub_le _ _ _).trans (le_trans (add_le_add h₁ h₂) (le_of_eq (by ring)))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
