import FengWangKac.BoltzmannCoerciveGaussians
import FengWangKac.BoltzmannEquilibrium

/-! # Pointwise control of the high energy contrast for a balanced collision -/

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

def coefficient (c C a A : ℝ) := gaussianFloor c A 1 * fraction c C a A ^ 2

theorem coefficient_pos (hf : TwoGaussians f c C a A) :
    0 < coefficient c C a A :=
  mul_pos (hf.floor_pos _) (pow_pos (fraction_pos hf) _)

def pairContrast (f g : Velocity → ℝ) (p : Pair) :=
  density f g p.1 + density f g p.2

def sumContrast (f g : Velocity → ℝ) (e : Event) :=
  pairContrast f g (before e) + pairContrast f g (after e)

theorem pair_nonneg (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A) (p : Pair) :
    0 ≤ pairContrast f g p := add_nonneg (density_nonneg hf hg _) (density_nonneg hf hg _)

theorem sum_nonneg (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A) (e : Event) :
    0 ≤ sumContrast f g e := add_nonneg (pair_nonneg hf hg _) (pair_nonneg hf hg _)

theorem single_collision (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (he : Equilibrium g) (hv : 2 ≤ ‖p.1‖) (hw : ‖p.2‖ ≤ 1) (hσ : 0 < sectorWeight p σ) :
    coefficient c C a A * density f g p.1 ≤ 2*exp 2*LongTime.dissipationDensity f (p,σ) +
      2*penalty c C a A p * sumContrast f g (p,σ) := by
  have h₁ : energy p/8 ≤ ‖p.1‖^2 := by
    unfold energy
    nlinarith only [hv,hw,norm_nonneg p.2]
  have h₂ : distance (f p.1) (g p.1) ≤ 2 * logCost c C A * energy p := by
    refine (distance_le hf hg _).trans ?_
    rw [mul_assoc, mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ hf.logCost_pos.le
    unfold energy
    nlinarith only [hv,sq_nonneg ‖p.2‖]
  obtain ⟨hu,hu'⟩ := sector_positive hσ
  have h := scalar (hf.pos _) (hg.pos _) (hf.local_floor hw) (hg.local_floor hw)
    (small_gaussian hf hg hu) (small_gaussian hf hg hu') (hf.floor_pos 1)
    (fraction_pos hf).le (fraction_le _ _ _ _) (penalty_pos hf p).le h₂
    (he p σ).symm (max_le_penalty hf hg h₁)
  rw [contrast_comm (f p.1 * f p.2)] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (penalty_pos hf p).le)))
  change density f g p.2 + density f g (outgoing p σ).1 + density f g (outgoing p σ).2 ≤
    (density f g p.1 + density f g p.2) + (density f g (outgoing p σ).1 +
      density f g (outgoing p σ).2)
  linarith only [density_nonneg hf hg p.1]

end HardRelaxation

end FengWangKac.Boltzmann
