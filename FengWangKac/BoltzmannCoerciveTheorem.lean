import FengWangKac.BoltzmannCoerciveNormalization

/-! # Hard sphere entropy coercivity under uniform two-sided Gaussian bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

/-- The constant is common to all measurable probability densities with the
same mass, momentum and energy as the equilibrium and the indicated bounds.
The upper and lower Gaussian exponents need not be close. -/
theorem coercivity (hg : TwoGaussians g c C a A) (hm : Measurable g)
    (he : Equilibrium g) : Coercive c C a A g := by
  by_contra hn
  choose u s ht hb using fun n : ℕ => normalize hg hm he hn
    (pow_pos (by norm_num : (0:ℝ) < 1/2) n)
  have hd : Vanishing c C a A g u s := by
    refine ⟨ht,Summable.of_nonneg_of_le (fun n =>
      mul_nonneg (sq_nonneg _) (production_nonneg (ht n).law)) hb ?_⟩
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact hd.impossible

theorem thermal_coercivity {w : Velocity} {τ : ℝ}
    (hg : TwoGaussians (thermal τ w) c C a A) :
    Coercive c C a A (thermal τ w) :=
  coercivity hg (continuous_thermal _ _).measurable (thermal_equilibrium _ _)

end HardRelaxation

end FengWangKac.Boltzmann
