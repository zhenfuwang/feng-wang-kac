import FengWangKac.BoltzmannCoerciveWindow

/-! # Recovering the contrast by spherical integration at fixed incoming velocities -/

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

open Metric

theorem signed_mean (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (he : Equilibrium g) (hR : 2 ≤ R)
    (hi : Integrable (fun σ => majorant c C a A R f g (p,σ)) surface) :
    (4*π/3)*coefficient c C a A * window R f g p ≤
      ∫ σ, majorant c C a A R f g (p,σ) ∂surface := by
  have hn : 0 ≤ ∫ σ, majorant c C a A R f g (p,σ) ∂surface := integral_nonneg
    (fun σ => majorant_nonneg hf hg hp R (p,σ))
  unfold window
  by_cases hv : p.1 ∈ ball (0:Velocity) R
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hv),zero_mul,mul_zero]
    exact hn
  rw [indicator_of_mem (mem_compl hv)]
  by_cases hw : p.2 ∈ ball (0:Velocity) 1
  · rw [indicator_of_mem hw,mul_one,mul_assoc,← sector_mean p,← integral_mul_const]
    rw [mem_ball,dist_zero_right] at hw hv
    exact integral_mono ((sector_integrable _).mul_const _) hi
      (signed hf hg hp he hR (le_of_not_gt hv) hw.le)
  rw [indicator_of_notMem hw,mul_zero,mul_zero]
  exact hn

end HardRelaxation

end FengWangKac.Boltzmann
