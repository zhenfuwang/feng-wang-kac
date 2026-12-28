import FengWangKac.BoltzmannCoerciveEnvelope

/-! # Strong local square convergence of the normalized logarithms -/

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

namespace Converges
variable (d : Converges c C a A g seq scale h)
include d

theorem error_int (hR : 1 ≤ R) (n : ℕ) :
    Integrable (localError R (logs g seq scale n) h) := by
  obtain ⟨_,hi,he⟩ := d.envelope hR
  exact hi.mono' (localError_meas (d.trial n).signal_meas d.continuous.measurable R).aestronglyMeasurable
    (he n)

theorem error_limit (hR : 1 ≤ R) :
    Tendsto (fun n => ∫ v, localError R (logs g seq scale n) h v) atTop (𝓝 0) := by
  obtain ⟨U,hi,he⟩ := d.envelope hR
  rw [← show (∫ _v : Velocity, (0:ℝ)) = 0 by simp]
  refine tendsto_integral_of_dominated_convergence U
    (fun n => (d.error_int hR n).aestronglyMeasurable) hi he ?_
  filter_upwards [d.logs_ae d.limit] with v hv
  by_cases hx : v ∈ ball (0:Velocity) R
  · simp only [localError,squareOn,indicator_of_mem hx,Pi.sub_apply]
    simpa only [sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using
      (hv.sub_const (h v)).pow 2
  simp only [localError,squareOn,indicator_of_notMem hx]
  exact tendsto_const_nhds

end Converges

end HardRelaxation

end FengWangKac.Boltzmann
