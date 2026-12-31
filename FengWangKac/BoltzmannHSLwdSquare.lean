import FengWangKac.BoltzmannHSLwdScalar

/-! # The angular square and the exact loss from radial variation -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

theorem slope_mul (hg : Positive g) (x : SphereFunction) (e : Direction) :
    g e * slope hg x e = x e := mul_div_cancel₀ _ (hg e).ne'

theorem excess_eq (b : Angular) (α : ℝ) (hg : Positive g) (x : SphereFunction)
    (z : Directions) :
    excess b α hg x z = b (dot z.1 z.2) *
      ((g z.1 + g z.2)/2 * (slope hg x z.1 - slope hg x z.2)^2 +
      α * (slope hg x z.1 - slope hg x z.2) * (g z.1 - g z.2)) := by
  let u := slope hg x
  unfold excess work
  change b _ * (x z.1 - x z.2) * (u z.1 - u z.2) + b _ * _ *
    (α * u z.1 - (u z.1)^2/2 - (α * u z.2 - (u z.2)^2/2)) = _
  rw [← slope_mul hg x z.1,← slope_mul hg x z.2]
  dsimp only [u]
  ring

theorem excess_zero (b : Angular) (hg : Positive g) (x : SphereFunction) (z : Directions) :
    excess b 0 hg x z = b (dot z.1 z.2) *
      ((g z.1 + g z.2)/2 * (slope hg x z.1 - slope hg x z.2)^2) := by
  simp only [excess_eq,zero_mul,add_zero]

theorem scalar_decrease (hb : First b) (ht : 0 < τ) (hg : Positive g) (hf : Positive f)
    (hv : Variation b τ 0 g x₀ f y₀) : scalarFI g x₀ ≤ scalarFI f y₀ := by
  refine le_trans (le_add_of_nonneg_right (mul_nonneg ht.le
    (integral_nonneg fun z => ?_))) (scalar_comparison hb hg hf hv)
  rw [excess_zero]
  exact mul_nonneg (b.nonneg _) (mul_nonneg
    (half_pos (add_pos (hg _) (hg _))).le (sq_nonneg _))

private theorem scalar_square {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (α u : ℝ) :
    -(α^2 / 2) * mismatch a c ≤ (a+c)/2 * u^2 + α * u * (a-c) := by
  have hp := add_pos ha hc
  unfold mismatch
  field_simp
  linarith only [sq_nonneg ((a+c)*u + α*(a-c))]

theorem radial_pointwise (b : Angular) (α : ℝ) (hg : Positive g) (x : SphereFunction)
    (z : Directions) :
    -(α^2/2) * (b (dot z.1 z.2) * mismatch (g z.1) (g z.2)) ≤ excess b α hg x z := by
  rw [excess_eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scalar_square (hg _) (hg _) α _) (b.nonneg _)

end ParticleFI
end FengWangKac.Boltzmann
