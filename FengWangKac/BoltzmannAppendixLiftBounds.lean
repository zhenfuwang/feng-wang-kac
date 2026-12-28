import FengWangKac.BoltzmannAppendixLiftPrincipal

/-! # Uniform parameters for one full interval of recoil angles -/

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

/-- These bounds are chosen independently of the Hessian contact level. -/
structure LiftBounds (f : Velocity → ℝ) (C s : ℝ) (v : Velocity) (x : Spin) (r R B : ℝ) : Prop where
  radius : 0 < x.1
  angle : r ≤ π/2
  one : 1 ≤ R
  speed : x.1 ≤ R
  amplify : 1 ≤ B
  baseHeight : height C s f v ≤ R^2
  partnerHeight : height C s f (partner v x) ≤ R^2
  baseScore : ‖slope f v‖ ≤ R
  partnerScore : ‖slope f (partner v x)‖ ≤ R
  pathHeight : ∀ θ ∈ Icc 0 r, height C s f (raised v x θ) ≤ R^2
  logarithm : ∀ θ ∈ Icc 0 r, |log (shiftRatio f v x θ)| ≤ 2 * R * x.1 * θ
  ratio : ∀ θ ∈ Icc 0 r, shiftRatio f v x θ ≤ B

namespace LiftBounds

theorem positive (h : LiftBounds f C s v z₀ r R B) : 0 < R := zero_lt_one.trans_le h.one
theorem B_pos (h : LiftBounds f C s v z₀ r R B) : 0 < B := zero_lt_one.trans_le h.amplify

theorem ratio_change (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ht : θ ∈ Icc 0 r) :
    |shiftRatio f v z₀ θ - 1| ≤ 2 * B * R * z₀.1 * θ := by
  have hp := shift_positive hw v z₀ θ
  have hh := h.ratio θ ht
  have he := (ratio_error (x := log (shiftRatio f v z₀ θ)) zero_le_one h.amplify
    (by rwa [exp_log hp,one_mul])).1
  rw [exp_log hp,one_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (h.logarithm θ ht) h.B_pos.le).trans_eq (by ring))

theorem height_change (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ht : θ ∈ Icc 0 r) :
    |shiftRatio f v z₀ θ * height C s f (raised v z₀ θ) - height C s f v| ≤
      4 * B * R^3 * z₀.1 * θ := by
  have he : |height C s f (raised v z₀ θ) - height C s f v| ≤ 2 * R * z₀.1 * θ := by
    rw [shifted_height hw,abs_neg]
    exact h.logarithm θ ht
  have hx := h.radius
  have hh := h.positive
  have hs := ht.1
  have hb := h.B_pos
  have hn := one_le_mul_of_one_le_of_one_le h.amplify (one_le_pow₀ h.one (n := 2))
  rw [show shiftRatio f v z₀ θ * height C s f (raised v z₀ θ) - height C s f v =
      (shiftRatio f v z₀ θ - 1) * height C s f (raised v z₀ θ) +
        (height C s f (raised v z₀ θ) - height C s f v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (hw.positive _)]
  have hu := mul_le_mul (h.ratio_change hw ht) (h.pathHeight θ ht) (hw.positive _).le (by positivity)
  linarith only [hu,he,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ R*z₀.1*θ)]

end LiftBounds

theorem recoil_distance (hx : 0 < z₀.1) (ht : θ ∈ Icc (0:ℝ) (π/2)) :
    ‖recoil θ z₀‖ ≤ 2*z₀.1*θ := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,recoil]
  have hh := (show FoldAngle θ from ⟨h,ht.2⟩).recoil_le z₀
  rw [abs_of_pos hx] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sin_le h.le) zero_le_two) hx.le).trans_eq (by ring))

theorem raised_span (v : Velocity) (hx : 0 < z₀.1) (ht : θ ∈ Icc (0:ℝ) (π/2)) :
    bracket (raised v z₀ θ) ≤ 3 * spanSize v z₀ := by
  have hs : Site v z₀ (π/2) := ⟨hx,half_pos pi_pos,le_rfl⟩
  refine (bracket_le_dist_add _ v).trans ?_
  rw [raised,add_sub_cancel_left]
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    simp only [recoil,zero_div,tan_zero,zero_smul,norm_zero,zero_add]
    linarith only [span_left v z₀,span_pos v z₀]
  have hh := (show FoldAngle θ from ⟨h,ht.2⟩).recoil_le z₀
  rw [abs_of_pos hx] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (Real.sin_le_one θ) hx.le,hs.speed,span_left v z₀]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
