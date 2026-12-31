import FengWangKac.BoltzmannHSUakAngular

/-! # Sharp velocity exponent attained in the strictly supercritical regime -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

open Fisher.LocalCap

def endpointPrice (b : Angular) (α B I : ℝ) :=
  endpointCost B I * ∫ s, s ^ α ∂angleMeasure b

theorem tested_endpoint (H : S.Limit φ u) (ht : 0 ≤ t)
    (hα : α ∈ Ioo (0:ℝ) 1) (h₀ : -2-γ = α)
    (hβ : Integrable (fun s : ℝ => s ^ α) (angleMeasure b)) :
    Tested (full b γ) (u t) α (endpointPrice b α (cubicCap f) (information f)) := by
  refine sample_cost S.base.folded hβ (H.density t ht).measurable (fun g hg s hs => ?_)
  have hw := ((H.varying ht).orbital γ s).abs_test
    ((hg.meas.comp measurable_snd).pow_const (2-α))
  simp only [orbitChange_eq] at hw
  apply hw.expect (fun z => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hg.nn _) _))
    (fun n z => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hg.nn _) _))
  intro n
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht
  exact endpoint_amplitude hf ⟨le_rfl,S.soft.2⟩ hα h₀ (S.cubic _ ht) (S.information _ ht)
    hg hs


theorem endpoint (H : S.Limit φ u) (ht : 0 ≤ t) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    Expected volume (fun v => |flux b γ (u t) v| ^ (3/(-1-γ)))
      (endpointPrice b (-2-γ) (cubicCap f) (information f) ^ (3/(-1-γ))) := by
  have ha : -2-γ ∈ Ioo (0:ℝ) 1 := ⟨by linarith [S.below],by linarith [S.soft.1]⟩
  rw [show 3/(-1-γ) = powerIndex (-2-γ) by
    rw [powerIndex,show 1+(-2-γ) = -1-γ by ring]]
  exact (tested_endpoint H ht ha rfl (hb.moment (by linarith))).flux_power ha
    (H.density t ht).measurable (H.difference_integrable ht)

theorem absolute_endpoint (H : S.Limit φ u) (ht : 0 ≤ t)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2) :
    Expected volume (fun v => absolute (full b γ) (u t) v ^ (3/(-1-γ)))
      (endpointPrice b (-2-γ) (cubicCap f) (information f) ^ (3/(-1-γ))) := by
  have ha : -2-γ ∈ Ioo (0:ℝ) 1 := ⟨by linarith [S.below],by linarith [S.soft.1]⟩
  rw [show 3/(-1-γ) = powerIndex (-2-γ) by
    rw [powerIndex,show 1+(-2-γ) = -1-γ by ring]]
  exact (tested_endpoint H ht ha rfl (hb.moment (by linarith))).absolute_power ha
    (H.density t ht).measurable

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
