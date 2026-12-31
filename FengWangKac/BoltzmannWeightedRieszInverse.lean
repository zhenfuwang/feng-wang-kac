import FengWangKac.BoltzmannWeightedRieszHardy

/-! # A weighted inverse-square bound uniform in time and in the center -/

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
namespace WeightedPotentials

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}
variable {j₀ : ℕ} {X₀ Y₀ μ θ σ χ P₀ D₀ : ℝ}
variable {F G : Velocity → ℝ} {x₀ : Velocity}
variable {d₀ : ℝ → ℝ}

def base (f : Velocity → ℝ) (x v : Velocity) := (‖v-x‖^2)⁻¹ * f v

theorem inverse_scheme (S : Scheme b γ f) (j : ℕ) (T : ℝ) :
    ∃ K > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T, ∀ x,
      Expected volume (fun v => bracket v^j * base (S.path n t) x v) K := by
  obtain ⟨B,hB,hb⟩ := PolynomialLimit.weighted_info (2*j+1) S T
  obtain ⟨M,hM,hm⟩ := S.moments (2*(2*j+1+1))
  refine ⟨4*(B/2+(8*degree j^2)*M),by positivity,?_⟩
  intro n t ht x
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht.1
  have he := root_energy j hs
  have hp (v) : 0 < PowerWeight.root j (S.path n t) v :=
    mul_pos (PowerWeight.weight_pos _ _) (Real.sqrt_pos.mpr (hs.density.pos _))
  have hr (v) : PowerWeight.root j (S.path n t) v^2 =
      bracket v^(2*(2*j+1+1)) * S.path n t v := by
    have hh := root_square j hs.density v
    rwa [Real.norm_of_nonneg (hp v).le,PowerWeight.weight_bracket] at hh
  have hi : Integrable (fun v => PowerWeight.root j (S.path n t) v^2) := by
    simp_rw [hr]
    exact moment_int hs.density hs.bounds (by omega)
  have hh := root_hardy ((root_c1 j hs).differentiable le_rfl) hp hi he x
  have hh' := hs.continuous.measurable
  refine (hh.mono (by unfold bracket; fun_prop)
    (fun v => mul_nonneg (pow_nonneg (bracket_pos _).le _)
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hs.density.pos v).le)) ?_).trans ?_
  · intro v
    rw [hr,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (bracket_ge_one _) (by omega)) (hs.density.pos _).le)
      (inv_nonneg.mpr (sq_nonneg _))
  have hk := hb n t ht
  have hl := hm n t ht.1
  gcongr

theorem inverse_limit (h : S.Limit φ u) (j : ℕ) (T : ℝ) :
    ∃ K > (0:ℝ), ∀ t ∈ Icc 0 T, ∀ x,
      Expected volume (fun v => bracket v^j * base (u t) x v) K := by
  obtain ⟨K,hK,hh⟩ := inverse_scheme S j T
  refine ⟨K,hK,fun t ht x => expected_limit (fun n => hh (φ n) t ht x) ?_ ?_⟩
  · intro n v
    exact mul_nonneg (pow_nonneg (bracket_pos v).le _)
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ((S.positive _ ht.1).pos v).le)
  exact (h.pointwise t ht.1).mono fun _ hx => (hx.const_mul _).const_mul _

end WeightedPotentials
end Continuation.Viscosity
end FengWangKac.Boltzmann
