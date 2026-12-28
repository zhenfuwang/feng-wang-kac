import FengWangKac.BoltzmannISVCorollary
import FengWangKac.BoltzmannPovznerGeometry

/-! # The transverse displacement in the angular second difference -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

def width (p : Pair) (σ : Direction) := 1 - cosine p σ ^ 2

def offset (p : Pair) (σ : Direction) :=
  (σ : Velocity) - cosine p σ • (incoming p : Velocity)

theorem width_eq (p : Pair) (σ : Direction) : width p σ = ‖offset p σ‖^2 := by
  rw [width,offset,norm_sub_sq_real,real_inner_smul_right,norm_smul,unit_norm,unit_norm,
    Real.norm_eq_abs,mul_one,sq_abs,real_inner_comm,cosine]
  ring

theorem width_nonneg (p : Pair) (σ : Direction) : 0 ≤ width p σ :=
  (width_eq p σ).symm ▸ sq_nonneg _

theorem offset_orthogonal (p : Pair) (σ : Direction) :
    ⟪relative p,offset p σ⟫_ℝ = 0 := by
  rw [← relative_eq,real_inner_smul_left,offset,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unit_norm,cosine]
  ring

theorem offset_inner (p : Pair) (σ : Direction) :
    ⟪p.1,offset p σ⟫_ℝ = ⟪p.2,offset p σ⟫_ℝ := by
  have h := offset_orthogonal p σ
  rwa [relative,inner_sub_left,sub_eq_zero] at h

def kick (p : Pair) (σ : Direction) := 2 * speed p * ⟪p.2,offset p σ⟫_ℝ

theorem kick_bound (p : Pair) (σ : Direction) (v : Velocity)
    (he : ⟪p.2,offset p σ⟫_ℝ = ⟪v,offset p σ⟫_ℝ) :
    kick p σ ^ 2 ≤ 4 * speed p ^ 2 * bracket v ^ 2 * width p σ := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v (offset p σ)) 2
  rw [sq_abs,mul_pow,← width_eq] at hh
  have hv : ‖v‖^2 ≤ bracket v^2 := by rw [bracket_sq]; linarith
  rw [kick,he,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_right hv (width_nonneg _ _))) (by positivity)).trans_eq ?_
  ring

end Relaxation

end FengWangKac.Boltzmann
