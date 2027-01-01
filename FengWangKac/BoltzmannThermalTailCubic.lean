import FengWangKac.BoltzmannThermalTailLayer

/-! # Uniform cubic control and continuity along a classical solution -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}

theorem cubic (hf : Density f) (hp : 3 < P) (hh : Decay f P X) (hX : 0 < X) :
    Expected volume (fun v => f v^3) (cube P X) := by
  have hn := sub_pos.mpr (ratio_lt hp)
  refine expected_limit (V := fun i v => min (f v) (2*2^i)^3)
    (fun i => (cubic_cut hf hp hh i).trans (sub_le_self _ (by positivity)))
    (fun i v => pow_nonneg (le_min (hf.nonneg _) (by positivity)) _) (ae_of_all _ ?_)
  intro v
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (f v))] with i hi
  rw [min_eq_left (hi.trans (le_mul_of_one_le_left (by positivity) one_le_two))]

theorem tail_eq (he : f =ᵐ[volume] g) (M : ℝ) : tail M f = tail M g := by
  apply integral_congr_ae
  filter_upwards [he] with v hv
  simp only [Superlevel.excess,hv]

theorem decay_eq (he : f =ᵐ[volume] g) (hd : Decay f P X) : Decay g P X := by
  intro M hM
  rw [← tail_eq he]
  exact hd M hM

theorem cubic_cont (hu : LogSolution b γ u T c C a A L) :
    ContinuousOn (fun t => ∫ v, u t v ^ 3) (Icc 0 T) := by
  have hi : Integrable (bell C a) := by
    simpa only [Continuation.power,mul_zero,pow_zero,one_mul] using
      power_bell 0 hu.initial.bounds.decay C
  refine continuousOn_of_dominated (F := fun t v => u t v ^ 3)
    (fun t ht => ((hu.slice t ht).continuous.pow 3).aestronglyMeasurable) ?_
    (hi.const_mul (C^2)) (ae_of_all _ fun v => (hu.continuous_time v).pow 3)
  intro t ht
  filter_upwards with v
  have hf := hu.slice t ht
  have hp := (hf.density.pos v).le
  have hb := hf.bounds.upper v
  have hC := hb.trans (bell_cap hf.bounds.upper_pos.le hf.bounds.decay.le v)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp _),pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hp hC 2) hb hp (sq_nonneg _)

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
