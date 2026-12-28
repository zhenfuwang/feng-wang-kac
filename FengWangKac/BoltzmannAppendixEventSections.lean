import FengWangKac.BoltzmannAppendixUpperContact

/-! # Two disintegrations of an integrable collision observable -/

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

def sectionAt (F : Event → ℝ) (v : Velocity) (p : Impact) := F ((v,p.1),p.2)

def samplesAt (F : Event → ℝ) (v : Velocity) (z : Spin × ℝ) :=
  sectionAt F v (impactMap v z)

def nested (W : Rate) (F : Event → ℝ) (v : Velocity) :=
  ∫ w, ∫ σ, W ((v,w),σ) * F ((v,w),σ) ∂surface

variable {Φ : Event → ℝ}

theorem section_measurable (hm : Measurable Φ) (v : Velocity) :
    Measurable (sectionAt Φ v) :=
  hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem law_criterion (W : Rate) (Φ : Event → ℝ) :
    Integrable Φ W.law ↔ Integrable (fun z : Velocity × Impact =>
      W ((z.1,z.2.1),z.2.2) * sectionAt Φ z.1 z.2) (volume.prod (volume.prod surface)) := by
  have hp := (measurePreserving_prodAssoc (volume : Measure Velocity)
    (volume : Measure Velocity) surface).symm
  exact W.pair.law_integrable.trans
    (hp.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).symm

theorem integral_nested (hi : Integrable Φ W.law) :
    (∫ v, nested W Φ v) = ∫ z, Φ z ∂W.law := by
  have hg : Integrable (fun z : Event => W z * Φ z) events := W.pair.law_integrable.mp hi
  have hh : (∫ z, Φ z ∂W.law) = ∫ z, W z * Φ z ∂events := W.pair.law_integral Φ
  rw [hh,integral_prod _ hg]
  exact (integral_prod _ hg.integral_prod_left).symm

theorem nested_int (hi : Integrable Φ W.law) : Integrable (nested W Φ) := by
  have hg : Integrable (fun z : Event => W z * Φ z) events := W.pair.law_integrable.mp hi
  exact hg.integral_prod_left.integral_prod_left

theorem integral_samples (hm : Measurable Φ) (hi : Integrable Φ (full b γ).law) :
    (∫ z, Φ z ∂(full b γ).law) =
      ∫ v, ∫ θ, ∫ x, samplesAt Φ v (x,θ) ∂spinLaw γ ∂angleMeasure b := by
  rw [← integral_nested hi]
  have hg := (law_criterion _ _).mp hi
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with v hv
  have hu := (impact_integrable b γ v (section_measurable hm v)).mpr hv
  have he := impact_integral b γ v (section_measurable hm v)
  rw [integral_prod_symm _ hu] at he
  exact (integral_prod _ hv).symm.trans he.symm

theorem section_integrable (hm : Measurable Φ) (hi : Integrable Φ (full b γ).law) :
    ∀ᵐ v ∂volume, Integrable (samplesAt Φ v) ((spinLaw γ).prod (angleMeasure b)) := by
  filter_upwards [((law_criterion _ _).mp hi).prod_right_ae] with v hv
  exact (impact_integrable b γ v (section_measurable hm v)).mpr hv

end Regularized
end Appendix

end FengWangKac.Boltzmann
