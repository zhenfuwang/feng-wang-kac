import FengWangKac.LandauStageMomentGrowth

/-! # Polynomial moment bounds uniform over all stopping levels -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

theorem moment_bound (a : InitialBounds) (f : Velocity → ℝ) (hT : 0 < T) (n : ℕ) :
    ∃ M > 0, ∀ {B S : ℝ} {Z : Extraction a B T f} (W : Run Z S),
      ∀ t ∈ Icc 0 S, (∫ v, bracket v ^ n * W.u t v) ≤ M := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro B S Z W t ht
    simp only [pow_zero,one_mul,W.mass t ht.1,le_refl]
  | succ n ih =>
    obtain ⟨M,hM,h⟩ := ih
    have := actionCost_pos a n
    refine ⟨|∫ v, bracket v ^ (n+1) * f v| + actionCost a n*M*T,by positivity,?_⟩
    intro B S Z W t ht
    exact W.power_step hM (h W) ht

end Stage

end Landau

end FengWangKac
