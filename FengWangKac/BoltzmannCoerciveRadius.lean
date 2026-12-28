import FengWangKac.BoltzmannCoerciveTail

/-! # One fixed radius absorbs the tail error for the entire Gaussian class -/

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

theorem remainder_vanishes (c C A : ℝ) (ha : 0 < a) :
    Tendsto (remainderFactor c C a A) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)).const_mul_atTop_of_neg
    (by linarith only [ha] : -(a/32) < 0)
  have h := (((tendsto_exp_atBot.comp ht).const_mul
    ((fraction c C a A)⁻¹*C)).const_mul 2).mul_const (errorFactor (a/32))
  unfold remainderFactor tailFactor
  simpa [Function.comp_def] using h

def Absorbs (c C a A R : ℝ) : Prop :=
  2 ≤ R ∧ 2*remainderFactor c C a A R ≤ tailCoefficient c C a A

theorem exists_radius (hg : TwoGaussians g c C a A) : ∃ R, Absorbs c C a A R := by
  have h := (remainder_vanishes c C A hg.decay).eventually
    (gt_mem_nhds (half_pos (tailCoefficient_pos hg)))
  obtain ⟨R,hR,he⟩ := ((eventually_ge_atTop 2).and h).exists
  exact ⟨R,hR,by linarith only [show remainderFactor c C a A R < _ from he]⟩

end HardRelaxation

end FengWangKac.Boltzmann
