import FengWangKac.BoltzmannAppendixRecoilPrimitive

/-! # Cancellation of the inverse speed against the derivative of the recoil -/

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

theorem weighted_eval (G H : Covector) (hp : 0 ≤ α) (z : Velocity) :
    |α * G z - H z| ≤ (|α-1| * ‖H‖ + α * ‖G-H‖) * ‖z‖ := by
  rw [show α * G z - H z = (α-1)*H z + α*(G-H) z by
        rw [ContinuousLinearMap.sub_apply];ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (eval_bound H z) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (eval_bound _ z) hp)

theorem centered_bound (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ)
    (hx : 0 < z₀.1) (hθ : θ ∈ Icc (0:ℝ) (π/2)) :
    |centeredSpeed f v z₀ θ| ≤
      (grade c C s A v * |shiftRatio f v z₀ θ - 1| +
        shiftRatio f v z₀ θ * shiftGap f K v z₀ θ) * √K * (2*z₀.1) := by
  have hk := zero_lt_one.trans_le ha.one
  have hp := shift_positive hw v z₀ θ
  refine (weighted_eval _ _ hp.le _).trans ?_
  refine mul_le_mul ?_ (recoil_speed_le hx hθ) (norm_nonneg _) ?_
  · rw [add_mul,mul_assoc,mul_assoc,shiftGap,scoreGap,div_mul_cancel₀ _ (sqrt_pos.mpr hk).ne',
      mul_comm (grade _ _ _ _ _),mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left ((grade_bound hw ha.cap hk.le v).trans_eq (mul_comm _ _)) (abs_nonneg _)) le_rfl
  have hg := grade_pos hw v
  unfold shiftGap scoreGap
  positivity

def radialCoefficient (f : Velocity → ℝ) (γ K : ℝ) (v ξ : Velocity) (x : Spin) (θ : ℝ) :=
  gainFactor γ θ * (2*slope f v ξ / K) * radialOne γ x ξ

theorem radial_payment (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ)
    (hγ : VerySoft γ) (hx : 0 < z₀.1) (hθ : FoldAngle θ)
    (ht : t ∈ Icc (0:ℝ) (π/2)) :
    |radialCoefficient f γ K v ξ z₀ θ * centeredSpeed f v z₀ t| ≤
      shiftCost f K (grade c C s A v) v z₀ t := by
  have hp := shift_positive hw v z₀ t
  have hg := grade_pos hw v
  have hq : 0 ≤ grade c C s A v * |shiftRatio f v z₀ t - 1| +
      shiftRatio f v z₀ t * shiftGap f K v z₀ t := by
    unfold shiftGap scoreGap
    positivity
  rw [radialCoefficient,abs_mul,abs_mul,abs_mul,abs_of_pos (zero_lt_one.trans_le (hθ.gain_ge hγ))]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hθ.gain_le hγ) (abs_nonneg _))
    (radialOne_le hγ hx ha.unit) (abs_nonneg _) (by positivity)) (centered_bound hw ha hx ht)
    (abs_nonneg _) (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_right (grade_coefficient hw ha) hq
  unfold shiftCost surcharge
  field_simp
  linarith only [he]

theorem radial_integral (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ)
    (hγ : VerySoft γ) (hx : 0 < z₀.1) (hθ : FoldAngle θ) :
    radialCoefficient f γ K v ξ z₀ θ * centeredShift f v z₀ θ ≤
      arcIntegral (shiftCost f K (grade c C s A v) v z₀) θ := by
  refine (le_abs_self _).trans (arc_control (J := fun t =>
    radialCoefficient f γ K v ξ z₀ θ * centeredShift f v z₀ t) hθ.1.le
    (by simp [centered_zero hw]) (shiftCost_continuous hw _ _ _ _ hθ.2) ?_)
  intro t ht
  have ht' := Icc_subset_Icc_right hθ.2 ht
  exact ⟨_,(centered_derivative hw v z₀ ht').const_mul _,radial_payment hw ha hγ hx hθ ht'⟩

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
