import FengWangKac.BoltzmannAppendixCompression

/-! # Operator bounds for the normalized derivative of a product -/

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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}

def pairSlope (f : Velocity → ℝ) (a b p q : Velocity) :=
  slope f a p + slope f b q

def pairBend (f : Velocity → ℝ) (a b p q r t : Velocity) :=
  bend f a p r + slope f a p * slope f b t +
    slope f b q * slope f a r + bend f b q t

theorem eval_bound (G : Covector) (ξ : Velocity) : |G ξ| ≤ ‖G‖ * ‖ξ‖ :=
  (Real.norm_eq_abs _).symm.le.trans (G.le_opNorm _)

theorem bilinear_bound (B : Bilinear) (ξ η : Velocity) :
    |B ξ η| ≤ ‖B‖ * ‖ξ‖ * ‖η‖ :=
  (eval_bound (B ξ) η).trans (mul_le_mul_of_nonneg_right (B.le_opNorm ξ) (norm_nonneg _))

theorem slope_eval (h : SlopeCap f C s K) (hk : 0 ≤ K) (v ξ : Velocity) :
    |slope f v ξ| ≤ √K * √(height C s f v) * ‖ξ‖ := by
  refine (eval_bound _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← Real.sqrt_mul hk]
  exact Real.le_sqrt_of_sq_le (h v)

theorem bend_eval (h : BendCap f C s K) (v ξ η : Velocity) :
    |bend f v ξ η| ≤ K * height C s f v * ‖ξ‖ * ‖η‖ :=
  (bilinear_bound _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h v) (norm_nonneg _)) (norm_nonneg _))

theorem pairSlope_bound (h : SlopeCap f C s K) (hk : 0 ≤ K) (a b p q : Velocity) :
    |pairSlope f a b p q| ≤ √K * (√(height C s f a)*‖p‖ + √(height C s f b)*‖q‖) := by
  rw [pairSlope,mul_add,← mul_assoc,← mul_assoc]
  exact (abs_add_le _ _).trans (add_le_add (slope_eval h hk _ _) (slope_eval h hk _ _))

theorem cross_bound (h : SlopeCap f C s K) (hk : 0 ≤ K) (a b p q : Velocity) :
    |slope f a p * slope f b q| ≤
      K * (√(height C s f a)*‖p‖) * (√(height C s f b)*‖q‖) := by
  rw [abs_mul]
  refine (mul_le_mul (slope_eval h hk _ _) (slope_eval h hk _ _) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  calc
    _ = (√K)^2 * (√(height C s f a)*‖p‖) * (√(height C s f b)*‖q‖) := by ring
    _ = _ := by rw [sq_sqrt hk]

theorem pairBend_bound (hw : Weight f c C s A) (h : SlopeCap f C s K)
    (h' : BendCap f C s K) (hk : 0 ≤ K) (a b p q r t : Velocity) :
    |pairBend f a b p q r t| ≤
      K * (√(height C s f a)*‖p‖ + √(height C s f b)*‖q‖) *
          (√(height C s f a)*‖r‖ + √(height C s f b)*‖t‖) := by
  unfold pairBend
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (bend_eval h' a p r) (cross_bound h hk a b p t)))
        (cross_bound h hk b a q r))) (bend_eval h' b q t)).trans_eq ?_)
  have ha := sq_sqrt (hw.positive a).le
  have hb := sq_sqrt (hw.positive b).le
  linear_combination - K * ‖p‖ * ‖r‖ * ha - K * ‖q‖ * ‖t‖ * hb

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
