import FengWangKac.BoltzmannHSLmFast

/-! # Almost everywhere convergence from summable errors -/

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



theorem recover (U : Space) : embed U = U := Lp.ext (ae_embed (L1.integrable_coeFn U))

theorem summable_ae (hs : ∀ n, Measurable (seq n)) (hi : ∀ n, Integrable (seq n))
    {U : Space} (he : ∀ᶠ n : ℕ in atTop,
      dist (embed (seq n)) U < (1/2:ℝ)^n) :
    ∀ᵐ x ∂volume, Tendsto (fun n => seq n x) atTop (𝓝 (U x)) := by
  have hu := L1.integrable_coeFn U
  have hm : Measurable (⇑U) := (Lp.stronglyMeasurable U).measurable
  have hc : Summable (fun n => velocityL1 (seq n) U) := by
    refine .of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
    filter_upwards [he] with n hn
    rw [Real.norm_of_nonneg (velocityL1_nonneg _ _),← dist_embed (hi n) hu,recover]
    exact hn.le
  let F := fun (n : ℕ) (x : Velocity) => ENNReal.ofReal |seq n x - U x|
  have hF (n : ℕ) : Measurable (F n) := ((hs n).sub hm).abs.ennreal_ofReal
  have ht : (∫⁻ x, ∑' n, F n x) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hF n).aemeasurable)]
    have hh (n) : (∫⁻ x, F n x) = ENNReal.ofReal (velocityL1 (seq n) U) :=
      (ofReal_integral_eq_lintegral_ofReal ((hi n).sub' hu).abs
        (ae_of_all _ fun _ => abs_nonneg _)).symm
    simp_rw [hh]
    exact hc.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hF) ht] with x hx
  have hv := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [F,Function.comp_def,ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_zero,Real.dist_eq] using hv

end Continuation.Viscosity
end FengWangKac.Boltzmann
