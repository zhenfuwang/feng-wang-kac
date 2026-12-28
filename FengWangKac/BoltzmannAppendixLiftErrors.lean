import FengWangKac.BoltzmannAppendixRadialVariation

/-! # Separating the local Hessian error and its one path integral -/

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

namespace LiftBounds

theorem error (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (hγ : VerySoft γ) (ht : θ ∈ Ioc 0 r) :
    centeredLift f γ K v ξ η z₀ θ - liftPrincipal f K v ξ η z₀ θ ≤
      12 * arcIntegral (rowCharge f C s K B R v ξ η z₀) θ + 104*B*R^2*θ^2 := by
  have h₁ := (le_abs_self _).trans (h.drift hw ha ht)
  have h₂ := (le_abs_self _).trans (h.mixed hw ha hγ ht)
  have h₃ := (le_abs_self _).trans (h.mixed hw (reverse_touch hw ha) hγ ht)
  have h₄ := (le_abs_self _).trans (h.radial hw ha hγ ht)
  rw [rowCharge_symmetry hw _ _ _ _ ξ η] at h₃
  rw [centeredLift,add_sub_cancel_left,div_le_iff₀ ha.positive_level]
  linarith only [h₁,h₂,h₃,h₄]

theorem base (h : LiftBounds f C s v z₀ r R B) (ha : BendTouch f C s K v ξ η) :
    |liftBase f K v ξ η (partner v z₀)| ≤ 4*R^2 := by
  have hk := ha.positive_level
  have hr := h.positive
  have hl (d : Velocity) (hd : ‖d‖ = 1) : |slope f v d| ≤ R := by
    refine (eval_bound _ _).trans ?_
    rw [hd,mul_one]
    exact h.baseScore
  have hw (d : Velocity) (hd : ‖d‖ = 1) : |slope f (partner v z₀) d| ≤ R := by
    refine (eval_bound _ _).trans ?_
    rw [hd,mul_one]
    exact h.partnerScore
  have h₁ := mul_le_mul (hl _ ha.left) (hw _ ha.right) (abs_nonneg _) hr.le
  have h₂ := mul_le_mul (hw _ ha.left) (hl _ ha.right) (abs_nonneg _) hr.le
  rw [← abs_mul] at h₁ h₂
  have h₃ := bend_eval ha.cap (partner v z₀) ξ η
  rw [ha.left,ha.right,mul_one,mul_one] at h₃
  have hh := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (h₃.trans (mul_le_mul_of_nonneg_left h.partnerHeight hk.le)))
  rw [liftBase]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_div,abs_of_pos hk,← le_sub_iff_add_le',div_le_iff₀ hk]
  linarith only [hh,one_le_pow₀ h.one (n := 2),ha.one,
    mul_nonneg (sub_nonneg.mpr ha.one) (sub_nonneg.mpr (one_le_pow₀ h.one (n := 2)))]

theorem full_error (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (hγ : VerySoft γ) (ht : θ ∈ Ioc 0 r) :
    liftedTest f γ K v ξ η z₀ θ ≤ 256 * B * R^2 * θ^2 +
      24 * arcIntegral (rowCharge f C s K B R v ξ η z₀) θ -
      bendPayment f C s K v ξ η z₀ θ := by
  have hθ : FoldAngle θ := Ioc_subset_Ioc_right h.angle ht
  have hh := Ioc_subset_Icc_self ht
  have hp := h.path_nonneg hw K ξ η θ
  have hb := h.B_pos
  have he := mul_le_mul_of_nonneg_left (h.error hw ha hγ ht)
    (zero_le_one.trans (hθ.gain_ge hγ))
  have he' := he.trans (mul_le_mul_of_nonneg_right (hθ.gain_le hγ) (by positivity))
  have hx := lift_principal_gain hw ha hγ z₀ hθ (h.ratio θ hh) (h.pathHeight θ hh)
  have hy := (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul (gain_quadratic hγ hθ) (h.base ha) (abs_nonneg _) (by positivity)))
  unfold liftedTest
  linarith only [hx,he',hy,mul_le_mul_of_nonneg_right h.amplify (by positivity : 0 ≤ R^2*θ^2)]

end LiftBounds

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
