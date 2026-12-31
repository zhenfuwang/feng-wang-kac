import FengWangKac.BoltzmannSliceBoundCriterion

/-! # A weighted layer estimate for weak powers -/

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

def layer (G F : Ω → ℝ) (p L : ℝ) (x : Ω) := min ((G x)^p) (L^p) * F x

omit [MeasurableSpace Ω] in
theorem layer_nn (hG : ∀ x, 0 ≤ G₁ x) (hF : ∀ x, 0 ≤ F₁ x)
    (hL : 0 < L) (p : ℝ) (x : Ω) : 0 ≤ layer G₁ F₁ p L x :=
  mul_nonneg (le_min (Real.rpow_nonneg (hG x) _) (by positivity)) (hF x)

theorem layer_int (hm : Measurable G₁) (hG : ∀ x, 0 ≤ G₁ x)
    (hi : Integrable F₁ μ) (hL : 0 < L) (p : ℝ) :
    Integrable (layer G₁ F₁ p L) μ := by
  refine hi.bdd_mul (((hm.pow_const p).min measurable_const).aestronglyMeasurable) ?_
  exact ⟨L^p,fun x => (Real.norm_of_nonneg (le_min (Real.rpow_nonneg (hG x) _)
    (Real.rpow_nonneg hL.le p))).le.trans (min_le_right _ _)⟩

def above (μ : Measure Ω) (G F : Ω → ℝ) (L : ℝ) := ∫ x in {x | L < G x}, F x ∂μ

theorem step (hm : Measurable G₁) (hG : ∀ x, 0 ≤ G₁ x)
    (hi : Integrable F₁ μ) (hF : ∀ x, 0 ≤ F₁ x) (hp : 0 < p₁)
    (hL : 0 < L) :
    (∫ x, layer G₁ F₁ p₁ (2*L) x ∂μ) ≤
      (∫ x, layer G₁ F₁ p₁ L x ∂μ) + (2*L)^p₁ * above μ G₁ F₁ L := by
  have hd : MeasurableSet {x | L < G₁ x} := measurableSet_lt measurable_const hm
  have he := hi.indicator hd
  unfold above
  rw [← integral_indicator hd,← integral_const_mul,← integral_add
    (layer_int hm hG hi hL p₁) (he.const_mul _)]
  refine integral_mono (layer_int hm hG hi (by positivity) _)
    ((layer_int hm hG hi hL p₁).add (he.const_mul _)) ?_
  intro x
  dsimp only
  by_cases hx : x ∈ {x | L < G₁ x}
  · rw [indicator_of_mem hx]
    exact le_add_of_nonneg_of_le (layer_nn hG hF hL _ _)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (hF _))
  have h : G₁ x ≤ L := le_of_not_gt hx
  rw [indicator_of_notMem hx,mul_zero,add_zero,layer,layer,
    min_eq_left (Real.rpow_le_rpow (hG x) h hp.le)]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hF x)

theorem layer_step (hm : Measurable G₁) (hG : ∀ x, 0 ≤ G₁ x)
    (hi : Integrable F₁ μ) (hF : ∀ x, 0 ≤ F₁ x) (hp : 0 < p₁)
    (hL : 0 < L) (hh : above μ G₁ F₁ L ≤ K*L^(-q)) :
    (∫ x, layer G₁ F₁ p₁ (2*L) x ∂μ) ≤
      (∫ x, layer G₁ F₁ p₁ L x ∂μ) + 2^p₁*K*L^(p₁-q) := by
  refine (step hm hG hi hF hp hL).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_))
  rw [Real.mul_rpow (by norm_num) hL.le,sub_eq_add_neg,Real.rpow_add hL]
  ring

def lowPrice (p q : ℝ) := (2:ℝ)^p/(2^(p-q)-1)

def highPrice (p q : ℝ) := (2:ℝ)^p/(1-2^(p-q))

theorem low_pos (hq : q < p₁) : 0 < lowPrice p₁ q :=
  div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hq)))

theorem high_pos (hq : p₁ < q) : 0 < highPrice p₁ q :=
  div_pos (by positivity) (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (sub_neg.mpr hq)))

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
