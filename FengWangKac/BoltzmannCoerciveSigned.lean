import FengWangKac.BoltzmannCoerciveEvent

/-! # Signed sector inequality with an integrable majorant -/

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

theorem fast_relative (hv : 2 ≤ ‖p.1‖) (hw : ‖p.2‖ ≤ 1) : 1 ≤ speed p := by
  exact (show 1 ≤ ‖p.1‖ - ‖p.2‖ by linarith only [hv,hw]).trans (norm_sub_norm_le _ _)

theorem signed (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (he : Equilibrium g)
    (hR : 2 ≤ R) (hv : R ≤ ‖p.1‖) (hw : ‖p.2‖ ≤ 1) (σ : Direction) :
    sectorWeight p σ * (coefficient c C a A * density f g p.1) ≤ majorant c C a A R f g (p,σ) := by
  have hn := mul_nonneg (coefficient_pos hf).le (density_nonneg hf hg p.1)
  rcases le_or_gt (sectorWeight p σ) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hn).trans (majorant_nonneg hf hg hp _ _)
  refine ((mul_le_of_le_one_left hn (sector_le _ _)).trans
    (single_collision hf hg he (hR.trans hv) hw h)).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (dissipation_positive hp _) (fast_relative (hR.trans hv) hw))
      (by positivity)) ?_
  unfold error
  rw [← mul_assoc, mul_assoc 2 (tailFactor _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (penalty_le hf (by linarith) hv) (by norm_num))
    (sum_nonneg hf hg _)

end HardRelaxation

end FengWangKac.Boltzmann
