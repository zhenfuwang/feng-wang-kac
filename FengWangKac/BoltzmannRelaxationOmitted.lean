import FengWangKac.BoltzmannRelaxationSpending

/-! # Evaluation of the omitted angular mass by rotational invariance -/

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

theorem omitted_mean (hf : LogSlice f c C a A L) (b : Angular) (n : ℕ) :
    Expected events (fun x => omitted b n (cosine x.1 x.2) * mass f x) (missing b n) := by
  have hp : Integrable (product f f) := hf.density.integrable.mul_prod hf.density.integrable
  have hm : Measurable (product f f) :=
    (hf.continuous.measurable.comp measurable_fst).mul (hf.continuous.measurable.comp measurable_snd)
  have hi : Integrable (fun x : Event => omitted b n (cosine x.1 x.2) * mass f x) events := by
    refine (hp.comp_fst surface).mono' (((omitted_measurable b n).comp measurable_cosine).mul
      (hm.comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards with x
    have hh := omitted_range b n (cosine x.1 x.2)
    have hv : 0 ≤ mass f x := (product_pos hf.density _).le
    rw [Real.norm_of_nonneg (mul_nonneg hh.1 hv)]
    exact mul_le_of_le_one_left hv hh.2
  refine ⟨hi,le_of_eq ?_⟩
  rw [integral_prod _ hi]
  have he (p : Pair) : (∫ σ, omitted b n (cosine p σ) * mass f (p,σ) ∂surface) =
      missing b n * product f f p := by
    change (∫ σ, omitted b n (dot (incoming p) σ) * product f f p ∂surface) = _
    rw [integral_mul_const,angular_integral _ _ pole]
    rfl
  simp only [he,integral_const_mul,mass_one hf.density,mul_one]

theorem expense_mean (hf : LogSlice f c C a A L) (hM : moment 3 f ≤ M)
    (b : Angular) (n : ℕ) (hε : 0 ≤ ε) :
    Expected events (expense b n ε f) (missing b n + ε * (surface.real univ * (18*M))) :=
  (omitted_mean hf b n).add ((comp_events hf hM).scale hε)

end Relaxation

end FengWangKac.Boltzmann
