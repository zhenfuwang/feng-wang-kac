import FengWangKac.BoltzmannAppendixJointGrazing

/-! # Deficits of covectors at a unit maximizing direction -/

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
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

def representative (G : Covector) : Velocity := (InnerProductSpace.toDual ℝ Velocity).symm G

theorem representative_norm (G : Covector) : ‖representative G‖ = ‖G‖ :=
  (InnerProductSpace.toDual ℝ Velocity).symm.norm_map _

theorem representative_eval (G : Covector) (z : Velocity) : ⟪representative G,z⟫_ℝ = G z :=
  InnerProductSpace.toDual_symm_apply

theorem representative_sub (G H : Covector) :
    ‖G-H‖ = ‖representative G - representative H‖ := by
  rw [← representative_norm (G-H)]
  unfold representative
  rw [map_sub]

theorem direction_gap (G : Covector) (a : ℝ) (hξ : ‖ξ‖ = 1) :
    ‖representative G - a • ξ‖^2 = ‖G‖^2 - 2*a*G ξ + a^2 := by
  rw [norm_sub_sq_real,representative_norm,real_inner_smul_right,representative_eval,
    norm_smul,hξ,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem direction_exact (hξ : ‖ξ‖ = 1) (hh : ℋ ξ = ‖ℋ‖) :
    representative ℋ = ℋ ξ • ξ := by
  rw [← sub_eq_zero,← norm_eq_zero]
  have h := direction_gap ℋ (ℋ ξ) hξ
  rw [hh] at h ⊢
  nlinarith only [h]

theorem covector_identity (G : Covector) (hξ : ‖ξ‖ = 1) (hh : ℋ ξ = ‖ℋ‖) :
    2*ℋ ξ*(G ξ - ℋ ξ) = ‖G‖^2 - ‖ℋ‖^2 - ‖G-ℋ‖^2 := by
  rw [representative_sub,direction_exact hξ hh,direction_gap G _ hξ,hh]
  ring

theorem direction_vanish (hξ : ‖ξ‖ = 1) (hh : ℋ ξ = ‖ℋ‖) (hp : ⟪ξ,z⟫_ℝ = 0) :
    ℋ z = 0 := by
  rw [← representative_eval,direction_exact hξ hh,real_inner_smul_left,hp,mul_zero]

theorem covector_gap (hξ : ‖ξ‖ = 1) (hh : ℋ ξ = ‖ℋ‖) (hg : ‖𝒢‖ ≤ ‖ℋ‖) :
    ‖𝒢-ℋ‖^2 ≤ 2*ℋ ξ*(ℋ ξ - 𝒢 ξ) := by
  linarith only [covector_identity 𝒢 hξ hh,pow_le_pow_left₀ (norm_nonneg _) hg 2]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
