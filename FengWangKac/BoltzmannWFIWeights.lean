import FengWangKac.BoltzmannWFISquare

/-! # Invariant lower coefficient for the angular Fisher form -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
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
namespace Weighted

def contrast (p : Pair) := ‖p.1‖^2 - ‖p.2‖^2
def averageW (p : Pair) := (weight p.1 + weight p.2)/2
def bias (p : Pair) := (weight p.1 - weight p.2)/2

/-- A coefficient common to the whole energy shell. -/
def common (p : Pair) := max 0 ((2+energy p)^2/4 - 2*pairSize p*speed p^2)

theorem common_nonneg (p : Pair) : 0 ≤ common p := le_max_left _ _

theorem averageW_pos (p : Pair) : 0 < averageW p :=
  half_pos (add_pos (weight_pos _) (weight_pos _))

theorem common_outgoing (p : Pair) (σ : Direction) : common (outgoing p σ) = common p := by
  simp [common,pairSize]

theorem averageW_eq (p : Pair) :
    averageW p = ((2+energy p)^2 + contrast p^2)/4 := by
  unfold averageW contrast weight energy
  ring

theorem bias_eq (p : Pair) : bias p = (2+energy p)*contrast p/2 := by
  unfold bias weight energy contrast
  ring

theorem contrast_eq (p : Pair) :
    contrast p = 2 * speed p * ⟪center p,(incoming p:Velocity)⟫_ℝ := by
  rw [mul_assoc,← real_inner_smul_right,relative_eq,center,relative,real_inner_smul_left,
    inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm p.1,contrast]
  ring

theorem contrast_sq (p : Pair) : contrast p^2 ≤ 2 * pairSize p * speed p^2 := by
  have hh := abs_real_inner_le_norm (center p) (incoming p:Velocity)
  rw [unit_norm,mul_one] at hh
  have hi := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hi
  have he : 4 * ‖center p‖^2 ≤ 2 * pairSize p := by
    rw [pairSize,energy_eq]
    linarith only [sq_nonneg (speed p)]
  rw [contrast_eq]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (speed p)),
    mul_le_mul_of_nonneg_right hi (sq_nonneg (speed p))]

theorem weight_matrix (p : Pair) :
    bias p^2 ≤ averageW p * (averageW p - common p) := by
  have hp := averageW_pos p
  have he : bias p^2 ≤ averageW p * contrast p^2 := by
    rw [bias_eq,averageW_eq]
    linarith only [sq_nonneg (contrast p ^ 2)]
  by_cases h : (2+energy p)^2/4 - 2*pairSize p*speed p^2 ≤ 0
  · rw [common,max_eq_left h,sub_zero,bias,averageW]
    linarith only [mul_pos (weight_pos p.1) (weight_pos p.2)]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  rw [common,max_eq_right (le_of_not_ge h),averageW_eq]
  linarith only [contrast_sq p,sq_nonneg (contrast p)]

theorem weight_error (p : Pair) : averageW p - common p ≤ 3 * pairSize p * speed p^2 := by
  rw [averageW_eq,common]
  linarith only [le_max_right (0:ℝ) ((2+energy p)^2/4 - 2*pairSize p*speed p^2),
    contrast_sq p,sq_nonneg (contrast p)]

end Weighted
end Fisher
end FengWangKac.Boltzmann
