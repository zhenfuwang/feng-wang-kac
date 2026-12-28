import FengWangKac.BoltzmannAppendixDualGap

/-! # The sharp squared score gap at a first derivative contact -/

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

def scoreGap (f : Velocity → ℝ) (K : ℝ) (v z : Velocity) :=
  ‖slope f z - slope f v‖ / √K

def shiftGap (f : Velocity → ℝ) (K : ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  scoreGap f K v (raised v x θ)

def grade (c C s A : ℝ) (v : Velocity) := jetScale c C s A * bracket v

theorem grade_scale (hw : Weight f c C s A) (v : Velocity) :
    jetScale c C s A ≤ grade c C s A v :=
  le_mul_of_one_le_right (zero_le_one.trans (scale_one hw)) (bracket_ge_one v)

theorem grade_one (hw : Weight f c C s A) (v : Velocity) : 1 ≤ grade c C s A v :=
  (scale_one hw).trans (grade_scale hw v)

theorem grade_pos (hw : Weight f c C s A) (v : Velocity) : 0 < grade c C s A v :=
  zero_lt_one.trans_le (grade_one hw v)

theorem grade_bound (hw : Weight f c C s A) (ha : SlopeCap f C s K) (hk : 0 ≤ K)
    (z : Velocity) : ‖slope f z‖ ≤ grade c C s A z * √K :=
  ((score_size hw ha hk).first z).trans_eq (by unfold grade;ring)

theorem grade_coefficient (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ) :
    |2*slope f v ξ / K| * √K ≤ 2*grade c C s A v := by
  have hk := zero_lt_one.trans_le ha.one
  rw [ha.contact,abs_div,abs_of_pos hk,abs_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ hk]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (grade_bound hw ha.cap hk.le v) zero_le_two) (sqrt_nonneg K)).trans_eq ?_
  rw [mul_assoc,mul_assoc,← sq,sq_sqrt hk.le,mul_assoc]

theorem shift_positive (hw : Weight f c C s A) (v : Velocity) (x : Spin) (θ : ℝ) :
    0 < shiftRatio f v x θ := div_pos (hw.pos _) (hw.pos v)

theorem score_damping (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ) (z : Velocity) :
    2*slope f v ξ / K * (slope f z ξ - slope f v ξ) ≤
      -log (f z / f v) - scoreGap f K v z ^ 2 := by
  have hk := zero_lt_one.trans_le ha.one
  rw [div_mul_eq_mul_div,covector_identity _ ha.unit ha.contact,scoreGap,div_pow,sq_sqrt hk.le,
    ha.equality,Real.log_div (hw.pos z).ne' (hw.pos v).ne']
  have he := ha.cap z
  unfold height at he ⊢
  field_simp
  linarith only [he]

theorem turn_bound (ha : SlopeTouch f C s K v ξ) (x : Spin) (hθ : FoldAngle θ) :
    |shiftTurn f v ξ x θ| ≤ 2*θ * (√K * shiftGap f K v x θ) := by
  have hk := zero_lt_one.trans_le ha.one
  have hz := direction_vanish ha.unit ha.contact (twist_perp x.2 ξ)
  rw [shiftTurn,map_smul,smul_eq_mul,abs_mul,shiftGap,scoreGap,mul_div_cancel₀ _ (sqrt_pos.mpr hk).ne']
  refine mul_le_mul (hθ.half_tan.trans (mul_le_mul_of_nonneg_left (Real.sin_le hθ.1.le)
    zero_le_two)) ?_ (abs_nonneg _) (mul_nonneg zero_le_two hθ.1.le)
  have he := eval_bound (slope f (raised v x θ) - slope f v) (twist x.2 ξ)
  rw [ContinuousLinearMap.sub_apply,hz,sub_zero] at he
  exact he.trans (mul_le_of_le_one_right (norm_nonneg _) ((twist_le _ _).trans_eq ha.unit))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
