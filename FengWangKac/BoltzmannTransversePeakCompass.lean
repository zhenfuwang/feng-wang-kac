import FengWangKac.BoltzmannTransversePeakSlots

/-! # A separated family of unit vectors perpendicular to the incoming velocity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

def third : Direction := ⟨EuclideanSpace.single 2 1,by simp⟩

def tangent (i : Fin n) : Velocity :=
  √(1-(i.val/(n:ℝ))^2) • (equator:Velocity) + (i.val/(n:ℝ)) • (third:Velocity)

theorem eq_third : ⟪(equator:Velocity),(third:Velocity)⟫_ℝ = 0 := by
  simp [equator,third,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

theorem perpendicular (i : Fin n) : ⟪circle 0,tangent i⟫_ℝ = 0 := by
  simp [tangent,pole,third,equator,EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply]

theorem third_inner (i : Fin n) :
    ⟪(third:Velocity),tangent i⟫_ℝ = i.val/(n:ℝ) := by
  simp [tangent,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (real_inner_comm _ _).trans eq_third]

theorem tangent_norm (i : Fin n) : ‖tangent i‖ = 1 := by
  have hn := count i
  have h : i.val/(n:ℝ) ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast i.isLt.le)
  have h₀ := sub_nonneg.mpr (pow_le_one₀ (by positivity) h (n := 2))
  have h₁ : ⟪tangent i,tangent i⟫_ℝ = 1 := by
    simp only [tangent,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      (real_inner_comm _ _).trans eq_third,eq_third]
    simp only [real_inner_self_eq_norm_sq,unit_norm]
    nlinarith only [Real.sq_sqrt h₀]
  rw [real_inner_self_eq_norm_sq] at h₁
  nlinarith only [h₁,norm_nonneg (tangent i)]

theorem tangent_gap (h : i₁ ≠ i₂) : 1/(n:ℝ) ≤ ‖tangent i₁ - tangent i₂‖ := by
  have hn := count i₁
  have ht := abs_real_inner_le_norm (third:Velocity) (tangent i₁ - tangent i₂)
  rw [unit_norm,one_mul,inner_sub_right,third_inner,third_inner,← sub_div,abs_div,
    abs_of_pos hn] at ht
  refine le_trans (div_le_div_of_nonneg_right ?_ hn.le) ht
  rw [le_abs]
  rcases lt_or_gt_of_ne h with hi|hi
  · right
    linarith only [show (i₁.val:ℝ)+1 ≤ i₂.val by exact_mod_cast (Fin.lt_def.mp hi)]
  left
  linarith only [show (i₂.val:ℝ)+1 ≤ i₁.val by exact_mod_cast (Fin.lt_def.mp hi)]

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
