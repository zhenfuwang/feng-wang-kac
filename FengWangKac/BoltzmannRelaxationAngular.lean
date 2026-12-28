import FengWangKac.BoltzmannRelaxationPenalty

/-! # Integrating the signed upper bound with the second angular moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

theorem cost_measurable (γ A R : ℝ) (hf : Continuous f) : Measurable (costPair γ A R f) := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hs := continuous_speed.measurable
  unfold costPair product penalty budget charge
  fun_prop

def majorant (b : Angular) (γ A R : ℝ) (f : Velocity → ℝ) (x : Event) :=
  product f f x.1 * bound b γ A R x

theorem angular_mean (hf : LogSlice f c C a A' L) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) (he : A = coefficient γ B (moment 2 f))
    (R : ℝ) (b : Angular) :
    Expected events (majorant b γ A R f) ((3/2) * ((2*A*R^3 - 2*moment 3 f) * b.betaTwo)) := by
  let H := fun x : Event => costPair γ A R f x.1 * secondWeight b (dot (incoming x.1) x.2)
  have eh : majorant b γ A R f = fun x => 3/2 * H x := by
    funext x
    unfold majorant bound H costPair
    change product f f x.1 * (3/2 * (penalty γ A R x.1 * secondWeight b (cosine x.1 x.2))) =
      3/2 * (product f f x.1 * penalty γ A R x.1 * secondWeight b (cosine x.1 x.2))
    ring
  have hp := cost_mean hf hγ hB he R
  have hs : Measurable (secondWeight b) :=
    (measurable_const.sub (measurable_id.pow_const (2:ℕ))).mul b.measurable
  have hm : Measurable H := ((cost_measurable γ A R hf.continuous).comp measurable_fst).mul
    (hs.comp measurable_cosine)
  have hi : Integrable H events := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun p => (b.second_integrable (incoming p)).const_mul (costPair γ A R f p),?_⟩
    change Integrable (fun p => ∫ σ, ‖costPair γ A R f p * secondWeight b (dot (incoming p) σ)‖ ∂surface)
    simp_rw [norm_mul,Real.norm_of_nonneg (b.second_nonneg _ _),integral_const_mul,b.second_integral]
    exact hp.integrable.norm.mul_const _
  rw [eh]
  apply Expected.scale _ (by norm_num : (0:ℝ) ≤ 3/2)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [H,integral_const_mul,b.second_integral,integral_mul_const]
  exact mul_le_mul_of_nonneg_right hp.le b.second_pos.le

end Relaxation

end FengWangKac.Boltzmann
