import FengWangKac.BoltzmannHighTailCone

/-! # Distribution functions and discounted contributions of high levels -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace HighTail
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

/-- The tail of the dyadic Lorentz sum with reciprocal index θ. -/
def Lorentz (f : Velocity → ℝ) (θ M X : ℝ) : Prop :=
  ∀ n : ℕ, (∑ i ∈ Finset.range n, (2^i*M)*(Superlevel.size (2^i*M) f)^θ) ≤ X

theorem size_volume (hf : Density f) (M : ℝ) :
    Superlevel.size M f = volume.real {v | M < f v} := by
  have he : gate M f = {v | M < f v}.indicator (fun _ => (1:ℝ)) := by
    ext v
    simp only [Superlevel.gate,Set.indicator,mem_setOf_eq]
  rw [Superlevel.size,he,integral_indicator (measurableSet_lt measurable_const hf.measurable),
    setIntegral_const,smul_eq_mul,mul_one]

theorem tail_tendsto (hf : Density f) (hM : 0 < M) :
    Tendsto (fun i : ℕ => tail (2^i*M) f) atTop (𝓝 0) := by
  have hl : Tendsto (fun i : ℕ => 2^i*M) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hM
  have ht : Tendsto (fun i : ℕ => tail (2^i*M) f) atTop (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun n => (excess_int hf
        (by positivity : 0 ≤ 2^n*M)).aestronglyMeasurable) ?_ hf.integrable ?_
    · refine Eventually.of_forall fun n => ae_of_all _ fun v => ?_
      rw [Real.norm_of_nonneg (excess_nn _ _ _)]
      exact max_le (sub_le_self _ (by positivity)) (hf.nonneg v)
    refine ae_of_all _ fun v => tendsto_const_nhds.congr' ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (f v))] with i hi
    exact (max_eq_right (sub_nonpos.mpr hi)).symm
  simpa only [integral_zero] using ht

theorem layer (hf : Density f) (hM : 0 < M) :
    tail M f ≤ M*Superlevel.size M f + tail (2*M) f := by
  rw [tail,Superlevel.size,tail,← integral_const_mul,← integral_add
    ((gate_int hf hM).const_mul M) (excess_int hf (by positivity))]
  apply integral_mono (excess_int hf hM.le)
    (((gate_int hf hM).const_mul M).add (excess_int hf (by positivity)))
  intro v
  rw [← exact_split,Pi.add_apply]
  unfold Superlevel.gate Superlevel.excess
  split
  · rw [one_mul,mul_one]
    linarith only [le_max_left (f v - 2*M) 0]
  rw [zero_mul,mul_zero,zero_add]
  exact le_max_right _ _

theorem powered (hf : Density f) (hM : 0 < M) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    (tail M f)^θ ≤ M^θ*(Superlevel.size M f)^θ + (tail (2*M) f)^θ := by
  have hn := size_nn M f
  rw [← Real.mul_rpow hM.le hn]
  exact (Real.rpow_le_rpow (tail_nn _ _) (layer hf hM) hθ.1.le).trans
    (Real.rpow_add_le_add_rpow (mul_nonneg hM.le hn) (tail_nn _ _) hθ.1.le hθ.2.le)

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
