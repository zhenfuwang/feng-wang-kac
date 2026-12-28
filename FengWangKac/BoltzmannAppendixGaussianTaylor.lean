import FengWangKac.BoltzmannAppendixGaussianJet

/-! # Second differences and transverse transport of the Gaussian factor -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

open Metric

theorem gauss_taylor (hs : 0 ≤ s) (v z : Velocity) :
    |gauss s (v+z) - gauss s v - fderiv ℝ (gauss s) v z| ≤ 6*s * ‖z‖^2 := by
  have hd := ((gauss_smooth s).fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hb (w : Velocity) (hw : w ∈ closedBall v ‖z‖) :
      ‖fderiv ℝ (gauss s) w - fderiv ℝ (gauss s) v‖ ≤ 6*s * ‖z‖ := by
    have h := (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd w) (fun w _ => gauss_second hs w) (mem_univ v) (mem_univ w)
    have he : ‖w-v‖ ≤ ‖z‖ := by rw [← dist_eq_norm]; exact mem_closedBall.mp hw
    exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have ht := (convex_closedBall v ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => (gauss_smooth s).differentiable (by norm_num) w) hb
    (mem_closedBall_self (norm_nonneg _))
    (by simp [mem_closedBall,dist_eq_norm] : v+z ∈ closedBall v ‖z‖)
  rw [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← sq] at ht
  exact ht

theorem gauss_symmetric (hs : 0 ≤ s) (v z : Velocity) :
    gauss s (v+z) + gauss s (v-z) - 2*gauss s v ≤ 12*s*‖z‖^2 := by
  have hp := (abs_le.mp (gauss_taylor hs v z)).2
  have hm := (abs_le.mp (gauss_taylor hs v (-z))).2
  rw [← sub_eq_add_neg,map_neg,norm_neg] at hm
  linarith only [hp,hm]

theorem recoil_perp (θ : ℝ) (x : Spin) : ⟪spoke x 0,recoil θ x⟫_ℝ = 0 := by
  have hi : ⟪circle 0,circle (π/2)⟫_ℝ = 0 := by simpa using circle_orthogonal 0
  unfold recoil spinTangent spoke
  rw [real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    LinearIsometryEquiv.inner_map_map,hi]
  ring

theorem gauss_transfer (s : ℝ) (v z : Velocity) (x : Spin) (he : ⟪spoke x 0,z⟫_ℝ = 0) :
    gauss s (v+z) * f (partner v x) =
      gauss s v * (gauss s (partner v x+z) * profile s f (partner v x)) := by
  have h : ⟪partner v x,z⟫_ℝ = ⟪v,z⟫_ℝ := by rw [partner,inner_sub_left,he,sub_zero]
  rw [profile,gauss,gauss,gauss,← mul_assoc,← mul_assoc,
    ← exp_add,← exp_add,norm_add_sq_real,norm_add_sq_real,h]
  congr 2
  ring

end Regularized
end Appendix

end FengWangKac.Boltzmann
