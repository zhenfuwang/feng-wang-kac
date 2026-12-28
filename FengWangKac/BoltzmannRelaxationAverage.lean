import FengWangKac.BoltzmannRelaxationOmitted

/-! # The unweighted collision defect from the full entropy production -/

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

theorem paid_integral (hi : Integrable (LongTime.dissipationDensity f) (full b γ).law) :
    Integrable (paid b γ f) events ∧ (∫ x, paid b γ f x ∂events) = 4*dissipationRate b γ f := by
  refine ⟨(full b γ).pair.law_integrable.mp hi,?_⟩
  refine ((full b γ).pair.law_integral (LongTime.dissipationDensity f)).symm.trans ?_
  change (∫ x, LongTime.dissipationDensity f x ∂(full b γ).law) = _
  rw [dissipationRate]
  ring

theorem small_defect (hf : LogSlice f c C a A L) (hM : moment 3 f ≤ M)
    (hi : Integrable (LongTime.dissipationDensity f) (full b γ).law)
    (hγ : VerySoft γ) (n : ℕ) (hε : 0 < ε) :
    defect f ≤ 2 * (missing b n + ε * (surface.real univ * (18*M))) +
      (n/ε)*(4 * dissipationRate b γ f) := by
  have he := expense_mean hf hM b n hε.le
  have hm : Integrable (fun x => expense b n ε f (reversal x)) events :=
    reversal_preserving.integrable_comp_of_integrable he.integrable
  have hr : (∫ x, expense b n ε f (reversal x) ∂events) = ∫ x, expense b n ε f x ∂events :=
    reversal_preserving.integral_comp' _
  obtain ⟨hp,hp'⟩ := paid_integral hi
  have hj : Integrable (fun x => expense b n ε f x + expense b n ε f (reversal x)) events :=
    he.integrable.add hm
  refine (integral_mono (discrepancy_int hf.density) (hj.add (hp.const_mul (n/ε)))
    (discrepancy_bound hf.density hγ b hε n)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hj (hp.const_mul _),integral_add he.integrable hm,hr,
    integral_const_mul,hp',← two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he.le zero_le_two) le_rfl

end Relaxation

end FengWangKac.Boltzmann
