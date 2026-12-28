import FengWangKac.BoltzmannAppendixLiftReduction

/-! # Quantitative control of the two rows selected by a bilinear contact -/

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

def shortage (f : Velocity → ℝ) (C s K : ℝ) (ξ η z : Velocity) :=
  height C s f z - bend f z ξ η / K

def rowGap (f : Velocity → ℝ) (C s K : ℝ) (ξ η z : Velocity) :=
  √(2 * height C s f z * shortage f C s K ξ η z)

theorem row_estimate (G : Covector) (hξ : ‖ξ‖ = 1) (hK : 0 < K) (hG : ‖G‖ ≤ K*L)
    (z : Velocity) :
    |G z - K*L*⟪ξ,z⟫_ℝ| ≤ K*√(2*L*(L-G ξ/K))*‖z‖ := by
  have he : ‖representative G - (K*L) • ξ‖^2 ≤ K^2 * (2*L*(L-G ξ/K)) := by
    rw [direction_gap G _ hξ]
    have hh := pow_le_pow_left₀ (norm_nonneg _) hG 2
    field_simp
    linarith only [hh]
  have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans he) (pow_pos hK 2)
  have hh : ‖representative G - (K*L) • ξ‖ ≤ K*√(2*L*(L-G ξ/K)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,sq_sqrt hn]
  have ha := abs_real_inner_le_norm (representative G - (K*L) • ξ) z
  rw [inner_sub_left,representative_eval,real_inner_smul_left] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

end Transport

open Transport
namespace BendTouch

theorem positive_level (ha : BendTouch f C s K v ξ η) : 0 < K :=
  zero_lt_one.trans_le ha.one

theorem shortage_nonneg (ha : BendTouch f C s K v ξ η) (z : Velocity) :
    0 ≤ shortage f C s K ξ η z := by
  apply sub_nonneg.mpr
  rw [div_le_iff₀ ha.positive_level,mul_comm]
  have he := bend_eval ha.cap z ξ η
  rw [ha.left,ha.right,mul_one,mul_one] at he
  exact (le_abs_self _).trans he

theorem left_row (ha : BendTouch f C s K v ξ η) (z d : Velocity) :
    |bend f z d η - K*height C s f z*⟪ξ,d⟫_ℝ| ≤ K*rowGap f C s K ξ η z * ‖d‖ := by
  have he := ((bend f z).flip.le_opNorm η)
  rw [ContinuousLinearMap.opNorm_flip,ha.right,mul_one] at he
  exact row_estimate _ ha.left ha.positive_level (he.trans (ha.cap _)) d

theorem right_row (ha : BendTouch f C s K v ξ η) (z d : Velocity) :
    |bend f z ξ d - K*height C s f z*⟪η,d⟫_ℝ| ≤ K*rowGap f C s K ξ η z * ‖d‖ := by
  have he := ((bend f z).le_opNorm ξ)
  rw [ha.left,mul_one] at he
  exact row_estimate _ ha.right ha.positive_level (he.trans (ha.cap _)) d

theorem shortage_zero (ha : BendTouch f C s K v ξ η) :
    shortage f C s K ξ η v = 0 := by
  rw [shortage,ha.contact,mul_div_cancel_left₀ _ ha.positive_level.ne',sub_self]

theorem row_zero (ha : BendTouch f C s K v ξ η) : rowGap f C s K ξ η v = 0 := by
  rw [rowGap,ha.shortage_zero,mul_zero,sqrt_zero]

theorem left_exact (ha : BendTouch f C s K v ξ η) (d : Velocity) :
    bend f v d η = K * height C s f v * ⟪ξ,d⟫_ℝ := by
  have hh := ha.left_row v d
  rw [ha.row_zero,mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

theorem right_exact (ha : BendTouch f C s K v ξ η) (d : Velocity) :
    bend f v ξ d = K * height C s f v * ⟪η,d⟫_ℝ := by
  have hh := ha.right_row v d
  rw [ha.row_zero,mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

end BendTouch
end Regularized
end Appendix

end FengWangKac.Boltzmann
