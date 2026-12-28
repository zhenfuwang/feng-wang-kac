import FengWangKac.BoltzmannRelaxationProduction

/-! # Time derivatives of the sixth moment and entropy on the regular flow -/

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

theorem sixth_derivative (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => moment 6 (u s)) (∫ v, sixth v * softQ b γ (u t) v) t := by
  have hf := hu.slice t (Ioo_subset_Icc_self ht)
  have hm := hf.continuous.measurable
  have hi := sixth_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => sixth v * u r v) (F' := fun r v => sixth v * softQ b γ (u r) v)
    (μ := volume) hε ?_ (weight_int hf (by decide))
    (sixth_continuous.measurable.mul ((measurable_angularProjection hm _).mul hm)).aestronglyMeasurable
    ?_ hi ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (weight_int (hu.slice s hs) (by decide : 0 < (6:ℕ))).aestronglyMeasurable
  · filter_upwards with v s hs
    rw [norm_mul,Real.norm_of_nonneg (sixth_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (soft_majorant (hu.slice s (Ioo_subset_Icc_self (he hs))) hb hγ v) (sixth_nonneg _)
  filter_upwards with v s hs
  exact (slice_derivative hu hb hγ v (he hs)).const_mul _

theorem entropy_derivative (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => boltzmannEntropy (u s)) (-dissipationRate b γ (u t)) t := by
  have hf := hu.slice t (Ioo_subset_Icc_self ht)
  have hm := hf.continuous.measurable
  have hi := energy_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  rw [← (full_dissipation hf hb hγ).2]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => log (u r v) * u r v)
    (F' := fun r v => entropySlope (u r) v * softQ b γ (u r) v)
    (μ := volume) hε ?_ (entropy_integrable hf)
    ((slope_test hf).measurable.mul ((measurable_angularProjection hm _).mul hm)).aestronglyMeasurable
    ?_ (hi.const_mul (slopeBound c C A)) ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (entropy_integrable (hu.slice s hs)).aestronglyMeasurable
  · filter_upwards with v s hs
    have hg := hu.slice s (Ioo_subset_Icc_self (he hs))
    exact (slope_test hg).majorant (soft_majorant hg hb hγ v)
  filter_upwards with v s hs
  have hd := slice_derivative hu hb hγ v (he hs)
  have hn := ((hu.slice s (Ioo_subset_Icc_self (he hs))).density.pos v).ne'
  convert (hd.log hn).mul hd using 1
  unfold entropySlope
  field_simp
  ring

end Relaxation

end FengWangKac.Boltzmann
