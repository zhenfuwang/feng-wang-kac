import FengWangKac.BoltzmannRelaxationPortion

/-! # The sixth moment production controls the third moment for very soft potentials -/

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

theorem production (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) (he : A' = coefficient γ B (moment 2 f))
    (ht : Threshold γ A' R) :
    (∫ v, sixth v * softQ b γ f v) ≤ (3/4 * b.betaTwo) * (A'*R^3 - moment 3 f) := by
  have ha : 0 ≤ A' := he.symm ▸ (coefficient_pos hf.density γ hB).le
  have hm := angular_mean hf hγ hB he R b
  have hi := (cover hb γ).integral_tendsto_of_countably_generated hm.integrable
  have hh := le_of_tendsto_of_tendsto ((sixth_cut_limit hf hb hγ).const_mul 4) hi
    ((eventually_good_cut hb).mono fun _ h => cut_bound ht ha hγ hf h hm.integrable)
  linarith only [hh.trans hm.le]

theorem uniform_production (hu : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ)
    (hB : CubicBound u B) :
    ∃ K, ∀ t ≥ 1, (∫ v, sixth v * softQ b γ (u t) v) ≤
      (3/4 * b.betaTwo) * (K - moment 3 (u t)) := by
  let A := coefficient γ B (moment 2 (u 0))
  obtain ⟨R,hR⟩ := threshold hγ A
  refine ⟨A*R^3,fun t ht => ?_⟩
  have ht' := zero_le_one.trans ht
  obtain ⟨_,_,_,_,_,hq⟩ := hu t ht'
  have hf := hq.slice _ (right_mem_Icc.mpr ht')
  have hm := moments hq hb hγ (right_mem_Icc.mpr ht')
  have he : A = coefficient γ B (moment 2 (u t)) := by
    rw [energy_conserved hf hq.initial hm]
  exact production hf hb hγ (hB t ht) he hR

end Relaxation

end FengWangKac.Boltzmann
