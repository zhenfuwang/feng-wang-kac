import FengWangKac.BoltzmannRightPeakLayers

/-! # Uniform integration at the high levels of a weak tail -/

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

theorem high (hm : Measurable G₁) (hG : ∀ x, 0 ≤ G₁ x)
    (hi : Integrable F₁ μ) (hF : ∀ x, 0 ≤ F₁ x) (hp : 0 < p₁)
    (hK : 0 ≤ K) (hq : p₁ < q)
    (h : ∀ L ≥ (1:ℝ), above μ G₁ F₁ L ≤ K*L^(-q)) :
    Expected μ (fun x => (G₁ x)^p₁ * F₁ x)
      ((∫ x, layer G₁ F₁ p₁ 1 x ∂μ) + highPrice p₁ q*K) := by
  have hq' := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
    (sub_neg.mpr hq))
  have hw (n : ℕ) :
      (∫ x, layer G₁ F₁ p₁ (2^n) x ∂μ) ≤ (∫ x, layer G₁ F₁ p₁ 1 x ∂μ) +
        highPrice p₁ q*K*(1-((2:ℝ)^n)^(p₁-q)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hb := layer_step hm hG hi hF hp (by positivity : 0 < (2:ℝ)^n)
        (h _ (one_le_pow₀ (by norm_num)))
      rw [pow_succ',Real.mul_rpow (by norm_num) (by positivity)]
      refine hb.trans ((add_le_add ih le_rfl).trans_eq ?_)
      unfold highPrice
      field_simp
      ring
  refine expected_limit (V := fun n => layer G₁ F₁ p₁ (2^n))
    (fun n => ⟨layer_int hm hG hi (by positivity) _,(hw n).trans
      (add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg (high_pos hq).le hK)
        (sub_le_self _ (by positivity))))⟩) (fun _ => layer_nn hG hF (by positivity) _) ?_
  filter_upwards with x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop (G₁ x))] with n hn
  rw [layer,min_eq_left (Real.rpow_le_rpow (hG x) hn hp.le)]

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
