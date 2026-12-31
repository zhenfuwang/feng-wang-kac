import FengWangKac.BoltzmannWeightedRieszSplit

/-! # The interpolated Riesz estimate for a single slice -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedPotentials

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}
variable {j₀ : ℕ} {X₀ Y₀ μ θ σ χ P₀ D₀ : ℝ}
variable {F G : Velocity → ℝ} {x₀ : Velocity}
variable {d₀ : ℝ → ℝ}

theorem interpolate_power (hν : 0 < ν₀) (hσ : 0 < σ) (he : σ < ν₀)
    (hB : 1 ≤ B) (hk : (j:ℝ)+22 ≤ (k:ℝ)*(1-σ/ν₀)) (v x : Velocity) :
    bracket v^j * ‖v-x‖^(-σ) ≤ B^(σ/ν₀) *
      (bracket v^(j+k) + (2^22 / bracket x^22 / B) * ‖v-x‖^(-ν₀)) := by
  let θ := σ/ν₀
  have hθ : θ ∈ Ioo (0:ℝ) 1 := ⟨div_pos hσ hν,(div_lt_one hν).mpr he⟩
  have hv := bracket_ge_one v
  have hb := zero_lt_one.trans_le hB
  have hz : 0 ≤ ‖v-x‖^(-ν₀)/B := by positivity
  have hh : 1 < ‖v-x‖^(-ν₀)/B → bracket x ≤ 2*bracket v := by
    intro h
    have h₁ := (one_lt_div hb).mp h
    have h₂ : ‖v-x‖ < 1 := by
      by_contra! ha
      exact (hB.trans_lt h₁).not_ge
        (Real.rpow_le_one_of_one_le_of_nonpos ha (neg_nonpos.mpr hν.le))
    have h₃ := bracket_le_dist_add x v
    rw [norm_sub_rev] at h₃
    linarith only [hv,h₂,h₃]
  have hi := split_scalar hθ hv (bracket_ge_one x) hz hh hk
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hi
    (Real.rpow_nonneg hb.le θ)).trans_eq ?_)
  · rw [Real.div_rpow (by positivity) hb.le,← Real.rpow_mul (norm_nonneg _),
      show -ν₀ * θ = -σ by unfold θ; field_simp]
    field_simp
  unfold θ
  ring

theorem interpolation (hν : 0 < ν₀) (hσ : 0 < σ) (he : σ < ν₀)
    (hB : 1 ≤ B) (hk : (j:ℝ)+22 ≤ (k:ℝ)*(1-σ/ν₀)) (hf : Measurable F)
    (hn : ∀ v, 0 ≤ F v) (h₁ : Expected volume (fun v => bracket v^(j+k) * F v) K)
    (h₂ : Expected volume (fun v => ‖v-x₀‖^(-ν₀) * F v) (R*bracket x₀^22*B)) :
    Expected volume (fun v => bracket v^j * (‖v-x₀‖^(-σ) * F v))
      (B^(σ/ν₀)*(K+2^22*R)) := by
  have hp := bracket_pos x₀
  have hb := zero_lt_one.trans_le hB
  have hc := (h₁.add (h₂.scale (by positivity : 0 ≤ 2^22/bracket x₀^22/B))).scale
    (Real.rpow_nonneg hb.le (σ/ν₀))
  refine (hc.mono (by unfold bracket; fun_prop) (fun v => by
    have := hn v
    have := bracket_pos v
    positivity) (fun v => ?_)).trans (le_of_eq ?_)
  · exact (le_of_eq (mul_assoc _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (interpolate_power hν hσ he hB hk v x₀)
        (hn _)).trans_eq (by ring))
  field_simp

end WeightedPotentials
end Continuation.Viscosity
end FengWangKac.Boltzmann
