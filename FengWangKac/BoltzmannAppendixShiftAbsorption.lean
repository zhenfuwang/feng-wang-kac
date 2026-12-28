import FengWangKac.BoltzmannAppendixShiftComparison

/-! # An angular absorption inequality uniform in the slope contact level -/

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

def shiftBudget (R : ℝ) (w : Velocity) := 10000 * R^4 * bracket w

theorem shiftBudget_lower (R : ℝ) (w : Velocity) : 10000 * R^4 ≤ shiftBudget R w :=
  le_mul_of_one_le_right (by positivity) (bracket_ge_one w)

theorem adjusted_bound (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ)
    (hγ : VerySoft γ) (hx : 0 < z₀.1) (hθ : FoldAngle θ)
    (ht : θ * grade c C s A v ^ 2 ≤ 1/1024) :
    adjusted f γ K v ξ z₀ θ ≤ shiftBudget (grade c C s A v) (partner v z₀) * θ^2 +
      arcIntegral (shiftCost f K (grade c C s A v) v z₀) θ - shiftPayment f K v z₀ θ := by
  have hc := core_bound hw ha hγ z₀ hθ ht
  have hr := radial_integral hw ha hγ hx hθ
  have hb := (le_abs_self ((gainFactor γ θ-1)*correction f K v ξ (partner v z₀))).trans
    ((abs_mul _ _).le.trans (mul_le_mul (gain_quadratic hγ hθ) (correction_bound hw ha _)
      (abs_nonneg _) (by positivity)))
  have hh := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (by positivity : 0 ≤ grade c C s A v ^ 4) (bracket_ge_one (partner v z₀))) (sq_nonneg θ)
  unfold adjusted shiftBudget
  linarith only [hc,hr,hb,hh,mul_nonneg (by positivity : 0 ≤ grade c C s A v ^ 4) (sq_nonneg θ)]

theorem adjusted_absorption (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ)
    (hγ : VerySoft γ) (hx : 0 < z₀.1) (hr : r ≤ π/2)
    (ht : r * grade c C s A v ^ 2 ≤ 1/1024) (hT : T * grade c C s A v ^ 2 ≤ 1/1024) :
    Absorption r T (shiftBudget (grade c C s A v) (partner v z₀)) (adjusted f γ K v ξ z₀) := by
  refine ⟨_,_,shiftCost_continuous hw K (grade c C s A v) v z₀ hr,
    shiftPayment_continuous hw K v z₀ hr,?_,?_⟩
  · intro t hs
    exact adjusted_bound hw ha hγ hx (Ioc_subset_Ioc_right hr hs)
      ((mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _)).trans ht)
  intro t _ a hA
  refine (surcharge_bound (shift_positive hw v z₀ t).le (grade_one hw v) hA.1
    ((mul_le_mul_of_nonneg_right hA.2 (sq_nonneg _)).trans hT) (shiftGap f K v z₀ t)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (shiftBudget_lower _ _) (sq_nonneg _))

theorem shift_absorption {τ : Spin → Spin} (hw : Weight f c C s A)
    (ha : SlopeTouch f C s K v ξ) (hγ : VerySoft γ) (h : Reflection γ τ)
    (hx : 0 < z₀.1) (hr : r ≤ π/2)
    (ht : r * grade c C s A v ^ 2 ≤ 1/1024) (hT : T * grade c C s A v ^ 2 ≤ 1/1024) :
    Absorption r T (f (partner v z₀) * (2 * shiftBudget (grade c C s A v) (partner v z₀)))
      (fun θ => shiftedTest f γ K v ξ θ z₀ + shiftedTest f γ K v ξ θ (τ z₀)) := by
  have h₁ := adjusted_absorption hw ha hγ hx hr ht hT
  have h₂ := adjusted_absorption hw ha hγ (show 0 < (τ z₀).1 by rwa [h.radius]) hr ht hT
  rw [h.partner_eq] at h₂
  rw [two_mul]
  exact ((h₁.add h₂).scale (hw.pos _).le).mono fun θ _ => (adjusted_sum h f K v ξ θ z₀).le

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
