import FengWangKac.BoltzmannSphereConvexChain

/-! # Scalar relative entropy chain rule at positive densities -/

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

theorem ell_tangent (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (log x - log z) * (y-x) ≤ ell y z - ell x z := by
  have hh := ell_nonneg hy.le hx
  rw [ell,log_div hy.ne' hx.ne'] at hh
  rw [ell,ell,log_div hy.ne' hz.ne',log_div hx.ne' hz.ne']
  linarith only [hh]

theorem ell_chain (hT : 0 ≤ T) (hg : IntervalIntegrable J volume 0 T)
    (he : ∀ t ∈ Icc 0 T, H t = H 0 + ∫ s in (0:ℝ)..t, J s)
    (hp : ∀ t ∈ Icc 0 T, 0 < H t) (hx : 0 < x) :
    ell (H T) x - ell (H 0) x = ∫ s in (0:ℝ)..T, (log (H s)-log x) * J s := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  rw [uIcc_of_le hT] at hcont
  have hc : ContinuousOn H (Icc 0 T) := (continuousOn_const.add hcont).congr he
  exact Primitive.convex_chain (F := fun t => ell (H t) x) hT hg he
    ((hc.log (fun t ht => (hp t ht).ne')).sub continuousOn_const)
    (fun s hs t ht => ell_tangent (hp s hs) (hp t ht) hx)

end HardRelaxation

end FengWangKac.Boltzmann
