import FengWangKac.BoltzmannRightPeakLayers

/-! # Integration of the small levels of a distribution function -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}

theorem low (hm : Measurable G₁) (hG : ∀ x, 0 ≤ G₁ x)
    (hi : Integrable F₁ μ) (hF : ∀ x, 0 ≤ F₁ x) (hp : 0 < p₁)
    (hK : 0 ≤ K) (hq : q < p₁)
    (h : ∀ L ∈ Ioc (0:ℝ) 1, above μ G₁ F₁ L ≤ K*L^(-q)) :
    (∫ x, layer G₁ F₁ p₁ 1 x ∂μ) ≤ lowPrice p₁ q*K := by
  let r := (1/2:ℝ)
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have hq' := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (sub_pos.mpr hq))
  have hw (n : ℕ) :
      (∫ x, layer G₁ F₁ p₁ 1 x ∂μ) ≤ (∫ x, layer G₁ F₁ p₁ (r^n) x ∂μ) +
        lowPrice p₁ q*K*(1-(r^n)^(p₁-q)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hb := layer_step hm hG hi hF hp (pow_pos hr (n+1))
        (h _ ⟨pow_pos hr _,pow_le_one₀ hr.le hr'.le⟩)
      have he : r^n = 2*r^(n+1) := by rw [pow_succ]; unfold r; ring
      refine ih.trans ?_
      rw [he,Real.mul_rpow (by norm_num) (pow_pos hr _).le]
      refine (add_le_add hb le_rfl).trans_eq ?_
      unfold lowPrice
      field_simp
      ring
  have ht : Tendsto (fun n : ℕ => (r^n)^p₁) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').rpow_const (Or.inr hp.le)
  refine ge_of_tendsto (show Tendsto (fun n : ℕ => (r^n)^p₁*(∫ x, F₁ x ∂μ) + lowPrice p₁ q*K)
    atTop (𝓝 (lowPrice p₁ q*K)) from by simpa using
      (ht.mul_const (∫ x, F₁ x ∂μ)).add_const (lowPrice p₁ q*K)) ?_
  filter_upwards with n
  refine (hw n).trans (add_le_add ?_ (mul_le_of_le_one_right
    (mul_nonneg (low_pos hq).le hK) (sub_le_self _ (by positivity))))
  rw [← integral_const_mul]
  exact integral_mono (layer_int hm hG hi (pow_pos hr _) _) (hi.const_mul _)
    fun x => mul_le_mul_of_nonneg_right (min_le_right _ _) (hF x)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
