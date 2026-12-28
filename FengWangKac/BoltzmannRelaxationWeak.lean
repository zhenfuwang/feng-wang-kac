import FengWangKac.BoltzmannRelaxationChange

/-! # Cutoff weak identity for the sixth moment -/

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

theorem cut_weak (hf : LogSlice f c C a A L)
    (he : GoodCut b ε) (hγ : VerySoft γ) :
    let W := cutoff b γ ε
    Integrable (fun x => product f f (before x) * collisionChange sixth x) W.law ∧
    (∫ v, sixth v * Q W f f v) =
      (1/2:ℝ) * ∫ x, product f f (before x) * collisionChange sixth x ∂W.law := by
  let W := cutoff b γ ε
  have hw := (he.part hγ).bounded
  have hc (j : ℕ) := Q_weak hw hf.density.integrable (cap_sixth j) (capTest_bound sixth j)
  have hq := Q_integrable hw hf.density.integrable hf.density.integrable
  have hi := sixth_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  have hu : Tendsto (fun j => ∫ v, capTest sixth j v * Q W f f v) atTop
      (𝓝 (∫ v, sixth v * Q W f f v)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j =>
      (cap_sixth j).aestronglyMeasurable.mul hq.aestronglyMeasurable)
      hi (fun j => ae_of_all _ fun v =>
        (norm_mul _ _).trans_le (mul_le_mul (cap_le j v) (cut_majorant hf he hγ v)
          (norm_nonneg _) (sixth_nonneg v))) ?_
    filter_upwards with v
    exact tendsto_const_nhds.congr' ((capTest_eventually sixth v).mono fun _ hj =>
      congrArg (fun y => y * Q W f f v) hj.symm)
  have hd := weight_int hf (by decide : 0 < (6:ℕ))
  have hb : Integrable (fun x => 4 * product (weight 6 f) (weight 6 f)
      (before x)) W.law := (hw.source (hd.mul_prod hd)).const_mul _
  let F := fun j x => product f f (before x) * collisionChange (capTest sixth j) x
  let G := fun x => product f f (before x) * collisionChange sixth x
  have hm (j : ℕ) : AEStronglyMeasurable (F j) W.law := (hc j).1.aestronglyMeasurable
  have ht : ∀ᵐ x ∂W.law, Tendsto (fun j => F j x) atTop (𝓝 (G x)) := by
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((capChange_eventually sixth x).mono fun _ hj =>
      congrArg (fun y => product f f (before x)*y) hj.symm)
  have hv := tendsto_integral_of_dominated_convergence _ hm hb
    (fun j => ae_of_all _ (cap_weight hf.density j)) ht
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht)
    (ae_of_all _ fun x => ?_),tendsto_nhds_unique hu ?_⟩
  · obtain ⟨j,hj⟩ := (capChange_eventually sixth x).exists
    rw [← hj]
    exact cap_weight hf.density j x
  exact (hv.const_mul (1/2:ℝ)).congr' (Eventually.of_forall fun j => (hc j).2.symm)

end Relaxation

end FengWangKac.Boltzmann
