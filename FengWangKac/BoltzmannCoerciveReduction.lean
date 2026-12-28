import FengWangKac.BoltzmannCoerciveRadius

/-! # Reduction of entropy coercivity to a fixed velocity ball -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

def tailPrice (c C a A : ℝ) := 4*exp 2 / tailCoefficient c C a A

theorem reduce_to_core (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (he : Equilibrium g)
    (hi : Integrable (density f g)) (hd : Integrable (cost f) events)
    (hR : Absorbs c C a A R) :
    entropy f g ≤ tailPrice c C a A * production f + 2 * core R f g := by
  have hh := tail hf hg hp he hi hd hR.1
  have hn : 0 ≤ entropy f g := integral_nonneg (density_nonneg hf hg)
  have ha := mul_le_mul_of_nonneg_right hR.2 hn
  rw [← sub_le_iff_le_add,tailPrice,div_mul_eq_mul_div,le_div_iff₀ (tailCoefficient_pos hg)]
  linarith only [ha,hh]

end HardRelaxation

end FengWangKac.Boltzmann
