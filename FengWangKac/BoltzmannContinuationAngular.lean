import FengWangKac.BoltzmannContinuationSide

/-! # Integration of the polynomial moment majorant over collision angles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

theorem angular_expectation (hm : Measurable F) (he : Expected volume F K) (b : Angular) :
    Expected events (fun x => F x.1 * secondWeight b (cosine x.1 x.2)) (K*b.betaTwo) := by
  let H := fun x : Event => F x.1 * secondWeight b (dot (incoming x.1) x.2)
  have hs : Measurable (secondWeight b) :=
    (measurable_const.sub (measurable_id.pow_const (2:ℕ))).mul b.measurable
  have hu : Measurable H := (hm.comp measurable_fst).mul (hs.comp measurable_cosine)
  have hi : Integrable H events := by
    refine (integrable_prod_iff hu.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun p => (b.second_integrable (incoming p)).const_mul (F p),?_⟩
    change Integrable (fun p => ∫ σ, ‖F p * secondWeight b (dot (incoming p) σ)‖ ∂surface)
    simp_rw [norm_mul,Real.norm_of_nonneg (b.second_nonneg _ _),integral_const_mul,b.second_integral]
    exact he.integrable.norm.mul_const _
  change Expected events H _
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [H,integral_const_mul,b.second_integral,integral_mul_const]
  exact mul_le_mul_of_nonneg_right he.le b.second_pos.le

def slopeCost (b : Angular) (γ : ℝ) (n : ℕ) (B M : ℝ) :=
  price n * (M+radialCost γ B) * b.betaTwo / 2

theorem major_mean (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) (b : Angular) (n : ℕ) :
    Expected events (major b γ n f)
      (4 * (slopeCost b γ n B (moment 2 f) * moment (2*(n+1)) f)) := by
  have hs := side_mean (k := 2*(n+1)) (by omega) hf hγ hB
  have hm := side_measurable hf.continuous.measurable (2*(n+1)) γ
  have hb : Measurable (both (side (2*(n+1)) γ f)) := hm.add (hm.comp measurable_swap)
  obtain ⟨hi,he⟩ := both_integral hs.integrable
  have h := angular_expectation hb
    ⟨hi,he.trans_le (mul_le_mul_of_nonneg_left hs.le zero_le_two)⟩ b
  exact ((h.scale (price_pos n).le).trans (by unfold slopeCost; apply le_of_eq; ring))

end Continuation

end FengWangKac.Boltzmann
