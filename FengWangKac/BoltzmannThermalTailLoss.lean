import FengWangKac.BoltzmannBalanceTailUniform

/-! # A starting estimate for clipped potentials using only the mass -/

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

theorem small_loss (hf : Density f) (hγ : VerySoft γ) (hM : 0 < M) :
    CappedLoss.Bound f γ M (HighTail.price γ M 1) := by
  obtain ⟨a,ha,he⟩ := HighTail.optimize hM one_pos γ
  rw [← he]
  intro x
  have hm := hf.measurable
  have hx := expectedReflection ((Morrey.scaled_price hγ ha).scale
    (by positivity : 0 ≤ 2*M*a^γ)) x
  have hz : Expected volume f (2*1) := ⟨hf.integrable,by rw [hf.mass]; norm_num⟩
  refine (hx.add (hz.scale (by positivity : 0 ≤ a^γ))).mono (by fun_prop)
    (fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (le_min (hf.nonneg _) hM.le)) ?_
  intro v
  by_cases hd : ‖x-v‖ < a
  · rw [norm_sub_rev v]
    exact le_add_of_le_of_nonneg (Morrey.local_loss ha
      ((min_le_right _ M).trans (by linarith only [hM] : M ≤ 2*M)) hd γ)
      (mul_nonneg (by positivity) (hf.nonneg v))
  have hu := le_of_not_gt hd
  rw [norm_sub_rev] at hu
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity)
    (localPower_nonneg γ (a⁻¹ • (x-v)))) (mul_le_mul
      (Real.rpow_le_rpow_of_nonpos ha hu (by linarith only [hγ.2]))
      (min_le_left _ _) (le_min (hf.nonneg _) hM.le) (by positivity))

theorem small (h : Prices γ P (Morrey.price γ + 2) K) (hγ : VerySoft γ) (hP : 3 ≤ P)
    (hf : Density f) (hX : 1 ≤ X) (hM : 0 < M) (hu : M ≤ 1) :
    CappedLoss.Bound f γ M (rate γ P K X M) := by
  intro x
  refine (small_loss hf hγ hM x).trans ?_
  have hi := (index_mem hγ).1
  have he : exponent γ P ≤ -γ/3 := by
    have hz := mul_le_mul_of_nonneg_right (by linarith only [hP] : 1 ≤ P) hi.le
    unfold exponent index
    unfold index at hz
    linarith only [hz]
  have hk := h.positive
  unfold HighTail.price rate
  rw [Real.one_rpow,mul_one]
  exact mul_le_mul ((show 2*(Morrey.price γ+1) ≤ K by linarith only [h.base]).trans
    (le_mul_of_one_le_right hk.le (Real.one_le_rpow hX hi.le)))
    (Real.rpow_le_rpow_of_exponent_ge hM hu he) (by positivity) (by positivity)

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
