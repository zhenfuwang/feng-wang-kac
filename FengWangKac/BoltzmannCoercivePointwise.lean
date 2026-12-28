import FengWangKac.BoltzmannCoerciveSummable

/-! # The original normalized logarithms have the same pointwise limit almost everywhere -/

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

namespace Vanishing
variable (d : Vanishing c C a A g seq scale)
include d

theorem residual_ae : ∀ᵐ v ∂volume,
    Tendsto (fun n => residual (logs g seq scale n) v) atTop (𝓝 0) := by
  have hh (k : ℕ) : ∀ᵐ v ∂volume,
      Tendsto (fun n => squareOn (1+k) (residual (logs g seq scale n)) v) atTop (𝓝 0) := by
    have hk : (1:ℝ) ≤ 1 + k := le_add_of_nonneg_right (Nat.cast_nonneg k)
    obtain ⟨_,_,he⟩ := Ito.summable_control (d.residual_integrable hk)
      (fun _ => squareOn_nonneg _ _) (d.residual_summable hk)
    exact he.mono fun _ h => h.1.tendsto_atTop_zero
  filter_upwards [ae_all_iff.mpr hh] with v hv
  obtain ⟨k,hk⟩ := exists_nat_gt ‖v‖
  have h₀ : v ∈ ball (0:Velocity) (1+k) := by
    rw [mem_ball,dist_zero_right]
    linarith only [hk]
  have ht := hv k
  simp only [squareOn,indicator_of_mem h₀] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
  rw [dist_zero_right,Real.norm_eq_abs]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [sq_abs])

theorem logs_ae
    (hh : ∀ v, Tendsto (fun n => reconstruct (logs g seq scale n) v) atTop (𝓝 (h v))) :
    ∀ᵐ v ∂volume, Tendsto (fun n => logs g seq scale n v) atTop (𝓝 (h v)) := by
  filter_upwards [d.residual_ae] with v hv
  simpa only [residual,sub_add_cancel,zero_add] using hv.add (hh v)

end Vanishing

end HardRelaxation

end FengWangKac.Boltzmann
