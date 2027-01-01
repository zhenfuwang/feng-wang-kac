import FengWangKac.BoltzmannHighTailIncrement

/-! # Transport of a full excess profile under a small clipped loss integral -/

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

theorem double (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : t ∈ Icc s T) (hM : 0 < M)
    (hh : CappedLoss.Majorant u γ (2*M) s T Z₀)
    (he : 2*b.betaTwo*(∫ y in Ioc s T, Z₀ y) < log 2) :
    tail (2*M) (u t) ≤ 2*tail M (u s) := by
  have hu := ht.1.trans ht.2
  obtain ⟨ε,hε,hε'⟩ := CappedLoss.choose_speed hu he
  let H := CappedLoss.liftLevel b s M ε Z₀
  have ha : H T ≤ 2*M := by
    unfold H CappedLoss.liftLevel
    rw [intervalIntegral.integral_of_le hu,mul_comm M]
    exact mul_le_mul_of_nonneg_right
      ((Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)).mp hε').le hM.le
  have hp : 0 < H t := by unfold H CappedLoss.liftLevel; positivity
  have hm := (hh.mono hM hε b ht (right_mem_Icc.mpr hu) ht.2).trans ha
  have hx := (hh.restrict le_rfl ht.2).comparison hl hs ht.1 hM hε (H := H) rfl hm
  rw [div_le_div_iff₀ hp hM] at hx
  refine (tail_mono (hl.density _ (hs.trans ht.1)) hp hm).trans ?_
  apply le_of_mul_le_mul_right _ hM
  exact hx.trans ((mul_le_mul_of_nonneg_left hm (tail_nn _ _)).trans_eq (by ring))

theorem cost (hs : s ≤ T) (hz : IntegrableOn Z₀ (Ioc s T)) (X : ℝ) :
    (∫ y in Ioc s T, (Z₀ y + X)) = (∫ y in Ioc s T, Z₀ y) + (T-s)*X := by
  rw [integral_add hz (integrable_const _),setIntegral_const,Real.volume_real_Ioc_of_le hs,
    smul_eq_mul]

theorem uncap (hf : Density f) (hM : 0 < M)
    (hh : ∀ i : ℕ, CappedLoss.Bound f γ (2*(2^i*M)) K) :
    IntegralLoss.Bound f γ K := by
  intro v
  refine expected_limit (fun n => hh n v) (fun n w => mul_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) (le_min (hf.nonneg _) (by positivity))) ?_
  refine ae_of_all _ fun w => tendsto_const_nhds.congr' ?_
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually (eventually_ge_atTop (f w/(2*M)))] with i hi
  have he : f w ≤ 2*(2^i*M) := ((div_le_iff₀ (by positivity : 0 < 2*M)).mp hi).trans_eq
    (by ring)
  simp only [min_eq_left he]

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
