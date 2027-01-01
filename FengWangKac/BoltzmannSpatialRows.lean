import FengWangKac.BoltzmannSpatialSplit

/-! # Uniform control of signed transfer rows for all very soft powers -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Comparison

theorem admissible (hγ : VerySoft γ) (hv : 0 < ν₀) (hu : ν₀ < 1) :
    ∃ a : ℝ, ∃ δ ∈ Ioo (0:ℝ) ν₀,
      ν₀ < (1+a)*δ+a*(3+γ) ∧ ν₀ < a*(2*γ+2)+1 := by
  obtain ⟨a,ha,hw⟩ := exists_between (by linarith : 0 < (1-ν₀)/4)
  obtain ⟨δ,hδ,he⟩ := exists_between (div_lt_self hv (by linarith : 1 < 1+a))
  exact ⟨a,δ,⟨(by positivity : 0 < ν₀/(1+a)).trans hδ,he⟩,
    by linarith only [(div_lt_iff₀ (by positivity : 0 < 1+a)).mp hδ,
      mul_pos ha (show 0 < 3+γ by linarith [hγ.1])],
    by linarith only [hw,mul_lt_mul_of_pos_left hγ.1 ha]⟩

theorem load_int (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (hi : ν₀ < (1+a)*δ+a*(3+γ)) (hj : ν₀ < a*(2*γ+2)+1) (I M : ℝ) :
    Integrable (load γ δ a I M) (angleMeasure b) :=
  ((hb.moment hi).const_mul _).add (((firstMoment hb hu).first.const_mul _).add
    ((hb.moment hj).const_mul _))

theorem rows (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : EndpointStrip.Strip u s T)
    (ht : s < t) (hu : ν₀ < 1) :
    ∃ K ≥ (0:ℝ), ∀ r ∈ Icc t T, Turns b γ (u r) K := by
  obtain ⟨a,δ,hd,hi,hj⟩ := admissible S.soft hb.exponent.1 hu
  obtain ⟨M,hm⟩ := interior hl hb hs ht hu hd
  let G := load γ δ a (Fisher.information f) M
  let K := max 0 (∫ s, G s ∂angleMeasure b)
  refine ⟨K,le_max_left _ _,fun r hr w => ⟨G,⟨load_int hb hu hi hj _ _,le_max_right _ _⟩,?_⟩⟩
  have h₁ := hs.1.trans (ht.le.trans hr.1)
  exact (angleMeasure_range hb.folded).mono fun _ h =>
    split_cost hl h₁ (hm r hr) (value_ae (hl.density r h₁)).symm hd.1.le h a w

theorem short_control (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : EndpointStrip.Strip u s T)
    (ht : s < t) (hu : ν₀ < 1) : ShortControl b γ u t T := by
  obtain ⟨K,hK,hh⟩ := rows hl hb hs ht hu
  have hi : IntegrableOn (fun _ => K) (Ioc t T) := integrableOn_const measure_Ioc_lt_top.ne
  exact WeightedRow.integrated hl (hs.1.trans ht.le) hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => ⟨hK,hh r (Ioc_subset_Icc_self hr)⟩)

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
