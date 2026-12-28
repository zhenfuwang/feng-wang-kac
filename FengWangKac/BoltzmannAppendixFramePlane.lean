import FengWangKac.BoltzmannAppendixFarForms

/-! # Realizing a plane rotation in the Haar frame while fixing the third axis -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

def arc (v w : Velocity) (t : ℝ) := cos t • v + sin t • w
def tangent (v w : Velocity) (t : ℝ) := -sin t • v + cos t • w

@[fun_prop] theorem continuous_arc (v w : Velocity) : Continuous (arc v w) := by
  unfold arc
  fun_prop

@[fun_prop] theorem continuous_tangent (v w : Velocity) : Continuous (tangent v w) := by
  unfold tangent
  fun_prop

theorem arc_derivative (v w : Velocity) (t : ℝ) :
    HasDerivAt (arc v w) (tangent v w t) t :=
  ((hasDerivAt_cos t).smul_const v).add ((hasDerivAt_sin t).smul_const w)

theorem tangent_derivative (v w : Velocity) (t : ℝ) :
    HasDerivAt (tangent v w) (-(arc v w t)) t := by
  convert (((hasDerivAt_sin t).neg).smul_const v).add ((hasDerivAt_cos t).smul_const w) using 1
  unfold arc
  module

@[simp] theorem arc_zero (v w : Velocity) : arc v w 0 = v := by simp [arc]
@[simp] theorem tangent_zero (v w : Velocity) : tangent v w 0 = w := by simp [tangent]

open Submodule in
theorem fixed_pair {u y : Velocity} (h : ‖v‖ = ‖u‖) (h' : ‖w‖ = ‖y‖)
    (he : ⟪v,w⟫_ℝ = ⟪u,y⟫_ℝ)
    (hz : ⟪z,v⟫_ℝ = 0) (hz' : ⟪z,w⟫_ℝ = 0) (hu : ⟪z,u⟫_ℝ = 0) (hy : ⟪z,y⟫_ℝ = 0) :
    ∃ F : Frame, frameMap F v = u ∧ frameMap F w = y ∧ frameMap F z = z := by
  let R : Orthogonal := reflection (ℝ ∙ (v - u))ᗮ
  let S : Orthogonal := reflection (ℝ ∙ (R w - y))ᗮ
  have hR : R v = u := reflection_sub h
  have hS : S u = u := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right]
    exact sub_eq_zero.mpr (by rw [← hR,R.inner_map_map,he,hR])
  have h₁ : R z = z := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right,hz,hu,sub_zero]
  have h₂ : S z = z := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right,hy,sub_zero]
    exact (congrArg (fun p => ⟪p,R w⟫_ℝ) h₁.symm).trans ((R.inner_map_map _ _).trans hz')
  obtain ⟨F,hF⟩ := frame_surjective (R.trans S)
  refine ⟨F,?_⟩
  rw [hF]
  have hs : S (R w) = y := reflection_sub (v := R w) (w := y) ((R.norm_map w).trans h')
  exact ⟨(congrArg S hR).trans hS,hs,(congrArg S h₁).trans h₂⟩

theorem rotate_axes (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (he : ⟪v,w⟫_ℝ = 0)
    (hz : ⟪z,v⟫_ℝ = 0) (hz' : ⟪z,w⟫_ℝ = 0) (t : ℝ) :
    ∃ F : Frame, frameMap F v = arc v w t ∧ frameMap F w = tangent v w t ∧ frameMap F z = z := by
  have he' := (real_inner_comm _ _).trans he
  have ha : ‖arc v w t‖^2 = 1 := by
    rw [arc,norm_add_sq_real]
    simp only [real_inner_smul_left,real_inner_smul_right,he,mul_zero,add_zero,
      norm_smul,Real.norm_eq_abs,sq_abs,hv,hw,mul_one]
    exact cos_sq_add_sin_sq t
  have hb : ‖tangent v w t‖^2 = 1 := by
    rw [tangent,norm_add_sq_real]
    simp only [real_inner_smul_left,real_inner_smul_right,he,mul_zero,add_zero,
      norm_smul,Real.norm_eq_abs,sq_abs,hv,hw,mul_one,neg_sq]
    exact sin_sq_add_cos_sq t
  refine fixed_pair (by nlinarith [norm_nonneg (arc v w t)])
    (by nlinarith [norm_nonneg (tangent v w t)]) ?_ hz hz' ?_ ?_
  · simp only [arc,tangent,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,he,he',hv,hw]
    ring
  · simp [arc,inner_add_right,real_inner_smul_right,hz,hz']
  simp [tangent,inner_add_right,real_inner_smul_right,hz,hz']

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
