import FengWangKac.BoltzmannSphereTest
import FengWangKac.BoltzmannSphereEntropy

/-! # Identifying the hard sphere dissipation in the relative entropy identity -/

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
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem gap_test (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hm : Measurable f) (hn : Measurable g) : QuadraticTest (logGap f g) (logCost c C A) := by
  refine ⟨hm.log.sub hn.log,add_nonneg (abs_nonneg _) hf.exponent.le,fun v => ?_⟩
  rw [Real.norm_eq_abs]
  exact distance_le hf hg v

theorem gap_change (hp : PositiveDensity f) (hq : PositiveDensity g) (he : Equilibrium g)
    (e : Event) : collisionChange (logGap f g) e * flux f e = cost f e := by
  have h₀ : collisionChange (entropySlope g) e = 0 := by
    rw [entropy_change hq,show product g g (after e) = product g g (before e) from he _ _,
      sub_self]
  have h : collisionChange (logGap f g) e =
      collisionChange (entropySlope f) e - collisionChange (entropySlope g) e := by
    unfold collisionChange entropySlope logGap
    ring
  rw [h,h₀,sub_zero,entropy_change hp,cost,LongTime.dissipationDensity,flux]
  ring

def spending (f : Velocity → ℝ) := -(16*π)⁻¹ * production f

theorem gap_dissipation (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hm : Measurable f) (hn : Measurable g) (hp : PositiveDensity f) (hq : PositiveDensity g)
    (he : Equilibrium g) : (∫ v, logGap f g v * Q sphereRate f f v) = spending f := by
  rw [weak hf hm (gap_test hf hg hm hn)]
  simp only [gap_change hp hq he,spending,production]

end HardRelaxation

end FengWangKac.Boltzmann
