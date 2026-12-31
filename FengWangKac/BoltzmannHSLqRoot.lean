import FengWangKac.BoltzmannHSLqSmooth

/-! # Continuity of density-weighted test fields in the square norm -/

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



theorem density_of_slice (hf : LogSlice f c C a A L) : Density f :=
  ⟨hf.continuous.measurable,fun v => (hf.density.pos v).le,hf.density.integrable,hf.density.mass⟩

theorem Density.rootL2 (hf : Density f) : MemLp (amplitude f) 2 volume := by
  apply (memLp_two_iff_integrable_sq hf.measurable.sqrt.aestronglyMeasurable).mpr
  simpa only [Real.sq_sqrt (hf.nonneg _)] using hf.integrable

theorem root_difference (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x - √y)^2 ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)]

theorem Density.weight (hf : Density f) (hm : Measurable G) (hb : ∀ v, ‖G v‖ ≤ K) :
    MemLp (amplitude f • G) 2 volume := by
  apply (hf.rootL2.mul_const K).mono (hf.measurable.sqrt.smul hm).aestronglyMeasurable
  filter_upwards with v
  simp only [amplitude,norm_smul,norm_mul]
  exact mul_le_mul_of_nonneg_left ((hb v).trans (le_abs_self K)) (norm_nonneg _)

theorem weight_bound (hf : Density f) (hg : Density g) (hm : Measurable G)
    (hb : ∀ v, ‖G v‖ ≤ K) :
    ‖vec volume (amplitude f • G) - vec volume (amplitude g • G)‖^2 ≤
      velocityL1 f g * K^2 := by
  have hv := hf.weight hm hb
  have hw := hg.weight hm hb
  rw [← vec_sub hv hw,vec_square (hv.sub hw),velocityL1,← integral_mul_const]
  refine integral_mono ((memLp_two_iff_integrable_sq_norm
    (hv.sub hw).aestronglyMeasurable).mp (hv.sub hw))
    ((hf.integrable.sub hg.integrable).abs.mul_const (K^2)) (fun v => ?_)
  change ‖√(f v) • G v - √(g v) • G v‖^2 ≤ |f v - g v| * K^2
  rw [← sub_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul (root_difference (hf.nonneg _) (hg.nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) (hb v) _) (sq_nonneg _) (abs_nonneg _)

theorem weight_strong (hs : ∀ n, Density (seq n)) (hf : Density f)
    (ht : Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0))
    (hm : Measurable G) (hb : ∀ v, ‖G v‖ ≤ K) :
    Tendsto (fun n => vec volume (amplitude (seq n) • G)) atTop
      (𝓝 (vec volume (amplitude f • G))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => Real.le_sqrt_of_sq_le (weight_bound (hs n) hf hm hb))
    (by simpa using (ht.mul_const (K^2)).sqrt)

end Continuation.Viscosity
end FengWangKac.Boltzmann
