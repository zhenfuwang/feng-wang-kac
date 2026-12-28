import FengWangKac.BoltzmannCoercivePointwise

/-! # Vanishing of the limiting logarithmic defect almost everywhere -/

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

theorem pair_limit
    (hs : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v) atTop (𝓝 (h v))) :
    ∀ᵐ p : Pair ∂volume, Tendsto (fun n => pairSum (seq n) p) atTop (𝓝 (pairSum h p)) := by
  have h₁ : ∀ᵐ p : Pair ∂volume, Tendsto (fun n => seq n p.1) atTop (𝓝 (h p.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hs
  have h₂ : ∀ᵐ p : Pair ∂volume, Tendsto (fun n => seq n p.2) atTop (𝓝 (h p.2)) :=
    Measure.quasiMeasurePreserving_snd.ae hs
  filter_upwards [h₁,h₂] with p hv hw
  exact hv.add hw

theorem violation_limit
    (hs : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v) atTop (𝓝 (h v))) :
    ∀ᵐ e ∂events, Tendsto (fun n => violation (seq n) e) atTop (𝓝 (violation h e)) := by
  have h₁ : ∀ᵐ e ∂events,
      Tendsto (fun n => pairSum (seq n) (before e)) atTop (𝓝 (pairSum h (before e))) :=
    Measure.quasiMeasurePreserving_fst.ae (pair_limit hs)
  filter_upwards [h₁,reversal_preserving.quasiMeasurePreserving.ae h₁] with e hv hw
  simp only [before_reverse] at hw
  exact hv.sub hw

theorem Vanishing.zero (d : Vanishing c C a A g seq scale)
    (hh : ∀ v, Tendsto (fun n => reconstruct (logs g seq scale n) v) atTop (𝓝 (h v))) :
    ∀ᵐ e ∂events, violation h e = 0 := by
  filter_upwards [d.cost_ae,violation_limit (d.logs_ae hh)] with e hd hv
  by_cases he : speed (before e) = 0
  · have hx : (before e).1 = (before e).2 := sub_eq_zero.mp (norm_eq_zero.mp he)
    have ht : after e = before e := unchanged hx _
    rw [violation,ht,sub_self]
  have hl := ((hv.pow 2).const_mul (c^2 * pairBell A (before e))).const_mul (speed (before e))
  have ht := le_of_tendsto_of_tendsto hl hd
    (Eventually.of_forall fun n => (d.trial n).violation_cost e)
  have h₁ : 0 < c^2 * pairBell A (before e) :=
    mul_pos (pow_pos (d.trial 0).base.lower_pos _) (exp_pos _)
  by_contra hx
  exact (mul_pos (lt_of_le_of_ne (speed_nonneg _) (Ne.symm he))
    (mul_pos h₁ (sq_pos_of_ne_zero hx))).not_ge ht

end HardRelaxation

end FengWangKac.Boltzmann
