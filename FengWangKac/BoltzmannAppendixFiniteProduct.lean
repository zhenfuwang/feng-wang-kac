import FengWangKac.BoltzmannAppendixEventSections

/-! # Finiteness of the weighted incoming collision measure without a relative speed cutoff -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def incomingProduct (h : Velocity → ℝ) (z : Event) := product h h (before z)

theorem incoming_meas (hh : Continuous h) : Measurable (incomingProduct h) :=
  (hh.measurable.comp (measurable_fst.comp measurable_fst)).mul
    (hh.measurable.comp (measurable_snd.comp measurable_fst))

theorem incoming_samples (h : Velocity → ℝ) (v : Velocity) (z : Spin × ℝ) :
    samplesAt (incomingProduct h) v z = h v * h (partner v z.1) := by
  change h v * h (draw v z.2 z.1).1 = _
  rw [draw_partner]

theorem incoming_product_int (hh : Input h K) (hγ : VerySoft γ) (hb : b.Cutoff) :
    Integrable (incomingProduct h) (full b γ).law := by
  letI := hb.angleFinite
  let Z := fun z : Velocity × Impact =>
    partnerRate b γ z.1 z.2 * sectionAt (incomingProduct h) z.1 z.2
  have hm := incoming_meas hh.continuous
  have hu : Measurable Z := ((full b γ).measurable.mul hm).comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hi (v) : Integrable (fun p => Z (v,p)) (volume.prod surface) := by
    apply (impact_integrable b γ v (section_measurable hm v)).mp
    change Integrable (samplesAt (incomingProduct h) v) _
    simp_rw [show samplesAt (incomingProduct h) v =
      fun z => h v * h (partner v z.1) from funext (incoming_samples h v)]
    exact ((hh.partner_int hγ v).comp_fst _).const_mul _
  refine (law_criterion _ _).mpr ((integrable_prod_iff hu.aestronglyMeasurable).mpr
    ⟨ae_of_all _ hi,?_⟩)
  refine (hh.integrable.mul_const ((angleMeasure b).real univ *
    momentCost γ K (∫ v, h v))).mono'
    hu.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with v
  have hn (p : Impact) : 0 ≤ Z (v,p) :=
    mul_nonneg ((full b γ).nonneg _) (mul_nonneg (hh.nonneg _) (hh.nonneg _))
  have he := impact_integral b γ v (section_measurable hm v)
  change (∫ z, samplesAt (incomingProduct h) v z ∂(spinLaw γ).prod (angleMeasure b)) =
    ∫ p, Z (v,p) ∂volume.prod surface at he
  simp_rw [incoming_samples] at he
  rw [integral_const_mul,integral_fun_fst (f := fun x : Spin => h (partner v x)),smul_eq_mul] at he
  simp_rw [Real.norm_of_nonneg (hn _)]
  rw [Real.norm_of_nonneg (integral_nonneg hn),← he]
  have hs := hh.moment hγ v
  have hp := (integral_mono (hh.partner_int hγ v) hs.integrable
    (fun x => le_mul_of_one_le_left (hh.nonneg _) (spinWeight_one x))).trans hs.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp measureReal_nonneg) (hh.nonneg v)

end Regularized
end Appendix

end FengWangKac.Boltzmann
