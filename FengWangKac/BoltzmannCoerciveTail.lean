import FengWangKac.BoltzmannCoerciveSections

/-! # The tail of symmetric entropy is controlled by hard sphere dissipation -/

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

theorem tail (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (he : Equilibrium g)
    (hi : Integrable (density f g)) (hd : Integrable (cost f) events) (hR : 2 ≤ R) :
    tailCoefficient c C a A * (entropy f g - core R f g) ≤
      2*exp 2*production f + remainderFactor c C a A R * entropy f g := by
  have h := majorant_integral hf hg hi hd R
  refine le_trans ?_ h.le
  rw [integral_prod _ h.integrable,tailCoefficient,mul_right_comm,
    mul_assoc _ (entropy _ _ - _),← window_mean hi R,← integral_const_mul]
  refine integral_mono_ae ((window_int hi R).const_mul _) h.integrable.integral_prod_left ?_
  filter_upwards [h.integrable.prod_right_ae] with p h₁
  exact signed_mean hf hg hp he hR h₁

end HardRelaxation

end FengWangKac.Boltzmann
