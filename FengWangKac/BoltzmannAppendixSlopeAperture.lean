import FengWangKac.BoltzmannAppendixShiftAbsorption

/-! # A common grazing aperture for the local and integrated gradient errors -/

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

theorem small_parameter (hB : 0 < B) (hM : 0 ≤ M) :
    ∃ ζ ∈ Ioc (0:ℝ) 1, ζ*M ≤ B := by
  let ζ := min 1 (B/(M+1))
  have hz : 0 < ζ := lt_min zero_lt_one (by positivity)
  refine ⟨ζ,⟨hz,min_le_left _ _⟩,?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hz.le).trans
    ((le_div_iff₀ (by positivity : 0 < M+1)).mp (min_le_right _ _))

theorem gradient_aperture (hM : 0 ≤ M) (c C s A : ℝ) :
    ∃ ζ ∈ Ioc (0:ℝ) 1, ∀ v : Velocity,
      aperture ζ v * grade c C s A v ^ 2 ≤ 1/1024 ∧
      M * aperture ζ v * grade c C s A v ^ 2 ≤ 1/1024 := by
  obtain ⟨ζ,hz,hb⟩ := small_parameter (by norm_num : (0:ℝ) < 1/1024)
    (by positivity : 0 ≤ (M+1)*jetScale c C s A ^ 2)
  refine ⟨ζ,hz,fun v => ?_⟩
  have hp := bracket_pos v
  have he : aperture ζ v * grade c C s A v ^ 2 = ζ * jetScale c C s A ^ 2 := by
    unfold aperture grade
    field_simp
  rw [mul_assoc M,he]
  have h := mul_nonneg hz.1.le (sq_nonneg (jetScale c C s A))
  constructor <;> linarith only [hb,h,mul_nonneg hM h]

theorem weighted_partner (hw : Weight f c C s A) (w : Velocity) :
    f w * bracket w ≤ C * polynomialPrice s 5 * tail 4 w := by
  have hh := (hw.bounds.upper w).trans
    (mul_le_mul_of_nonneg_left (polynomial_bound hw.bounds.decay 5 w) hw.bounds.upper_pos.le)
  refine (mul_le_mul_of_nonneg_right hh (bracket_pos w).le).trans_eq ?_
  have he : tail 5 w * bracket w = tail 4 w := by simpa using tail_cancel 4 1 w
  rw [← mul_assoc C,mul_assoc (C * _),he]

def gradientPrice (c C s A : ℝ) :=
  20000 * jetScale c C s A ^ 4 * (C * polynomialPrice s 5)

theorem gradientPrice_nonneg (hw : Weight f c C s A) : 0 ≤ gradientPrice c C s A :=
  mul_nonneg (by positivity) (mul_nonneg hw.bounds.upper_pos.le (polynomialPrice_pos hw.bounds.decay _).le)

theorem shift_budget (hw : Weight f c C s A) (v : Velocity) (x : Spin) :
    f (partner v x) * (2 * shiftBudget (grade c C s A v) (partner v x)) ≤
      gradientPrice c C s A * envelope v x := by
  have he := mul_le_mul_of_nonneg_left (weighted_partner hw (partner v x))
    (by positivity : 0 ≤ 20000 * grade c C s A v ^ 4)
  unfold shiftBudget gradientPrice envelope grade at *
  linarith only [he]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
