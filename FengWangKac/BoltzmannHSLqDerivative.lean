import FengWangKac.BoltzmannHSLqRoot

/-! # Pass compact test integrals to square roots and full densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Bernstein

theorem inner_root_tendsto (hs : ∀ n, Density (seq n)) (hf : Density f)
    (ht : Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0))
    (hc : Continuous ψ) (hc' : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ v, ψ v * amplitude (seq n) v) atTop
      (𝓝 (∫ v, ψ v * amplitude f v)) := by
  let V (v : Velocity) := (pole : Velocity)
  have hm : Measurable V := measurable_const
  have hb : ∀ v, ‖V v‖ ≤ 1 := fun _ => (unit_norm _).le
  have hw : MemLp (ψ • V) 2 volume :=
    (hc.smul (continuous_const (y := (pole : Velocity)))).memLp_of_hasCompactSupport
      hc'.smul_right
  have he {g} (hg : Density g) : ⟪vec volume (ψ • V),vec volume (amplitude g • V)⟫_ℝ =
      ∫ v, ψ v * amplitude g v := by
    rw [vec_inner hw (hg.weight hm hb)]
    apply integral_congr_ae
    filter_upwards with v
    change ⟪ψ v • (pole : Velocity),amplitude g v • (pole : Velocity)⟫_ℝ = _
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,unit_norm,
      one_pow,mul_one]
  simp_rw [← he hf,fun n => (he (hs n)).symm]
  exact tendsto_const_nhds.inner (weight_strong hs hf ht hm hb)

theorem inner_test_tendsto (hs : ∀ n, Density (seq n)) (hf : Density f)
    (ht : Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0))
    (hc : Continuous ψ) (hc' : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ v, ψ v * seq n v) atTop (𝓝 (∫ v, ψ v * f v)) := by
  obtain ⟨C,hC⟩ := hc'.exists_bound_of_continuous hc
  have hi {g} (hg : Density g) := hg.integrable.bdd_mul hc.aestronglyMeasurable ⟨C,hC⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (show Tendsto _ _ (𝓝 0) from by simpa only [mul_zero] using ht.const_mul C)
  rw [← integral_sub (hi (hs n)) (hi hf),velocityL1,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono ((hi (hs n)).sub (hi hf)).norm
    (((hs n).integrable.sub hf.integrable).abs.const_mul C) (fun v => ?_)
  simp only [← mul_sub,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC v) (abs_nonneg _)

end Continuation.Viscosity
end FengWangKac.Boltzmann
