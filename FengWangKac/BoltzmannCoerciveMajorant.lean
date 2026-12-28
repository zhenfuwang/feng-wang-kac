import FengWangKac.BoltzmannCoerciveError

/-! # A uniform integrated bound for the collision majorant -/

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

def remainderFactor (c C a A R : ℝ) :=
  2*tailFactor c C a A R * errorFactor (a/32)

theorem majorant_integral (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hi : Integrable (density f g)) (hd : Integrable (cost f) events) (R : ℝ) :
    Expected events (majorant c C a A R f g)
      (2*exp 2*production f + remainderFactor c C a A R * entropy f g) := by
  have hu : Expected events (cost f) (production f) := ⟨hd,le_rfl⟩
  have hv := error_integral (div_pos hf.decay (by norm_num : (0:ℝ) < 32))
    (density_nonneg hf hg) hi
  unfold remainderFactor
  rw [mul_assoc (2*tailFactor _ _ _ _ _)]
  exact (hu.scale (by positivity)).add
    (hv.scale (mul_nonneg (by norm_num) (tailFactor_pos hf _).le))

end HardRelaxation

end FengWangKac.Boltzmann
