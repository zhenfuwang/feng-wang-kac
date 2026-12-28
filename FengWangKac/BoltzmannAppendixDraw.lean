import FengWangKac.BoltzmannAppendixMask

/-! # An almost-everywhere frame formula for the cutoff bilinear operator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

def cutImpact (f g : Velocity → ℝ) (ε : ℝ) (v : Velocity) (p : Impact) :=
  retained ε v p * (product f g (outgoing (v,p.1) p.2) - product f g (v,p.1))

def cutSpin (f g : Velocity → ℝ) (ε : ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  mask ε s x.1 * (f (v+kick s x)*g (partner v x-kick s x) - f v*g (partner v x))

def drift (γ : ℝ) (f g : Velocity → ℝ) (ε : ℝ) (v : Velocity) (s : ℝ) :=
  ∫ x, cutSpin f g ε v s x ∂spinLaw γ

theorem cutImpact_meas (hf : Continuous f) (hg : Continuous g) (ε : ℝ) (v : Velocity) :
    Measurable (cutImpact f g ε v) := by
  have hm : Measurable (product f g) :=
    (hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  exact (retained_measurable ε v).mul
    ((hm.comp (continuous_outgoing.measurable.comp (fixFirst_meas v))).sub
      (hm.comp (measurable_const.prodMk measurable_fst)))

theorem cutImpact_draw (f g : Velocity → ℝ) (γ ε : ℝ) (v : Velocity) (s : ℝ) :
    (∫ x, cutImpact f g ε v (impactMap v (x,s)) ∂spinLaw γ) = drift γ f g ε v s := by
  refine integral_congr_ae ?_
  filter_upwards [spinLaw_pos γ] with x hx
  rw [impactMap,cutImpact,retained_draw ε v s hx,draw_outgoing v s hx,draw_partner]
  rfl

theorem cutImpact_int (hf : Integrable f) (hg : Integrable g) (he : GoodCut b ε)
    (hγ : VerySoft γ) :
    ∀ᵐ v ∂volume, Integrable (fun p => partnerRate b γ v p * cutImpact f g ε v p)
      (volume.prod surface) := by
  have hw := cutoff_frequency he.folded hγ.nonpos he.range.1 he.range.2
  have hi := ((cutoff b γ ε).pair.law_integrable).mp
    (hw.move (f := product f g) (hf.mul_prod hg))
  have hp := (measurePreserving_prodAssoc (volume : Measure Velocity)
    (volume : Measure Velocity) surface).symm
  have hj := hp.integrable_comp_of_integrable hi
  filter_upwards [hj.prod_right_ae] with v hv
  simp only [cutImpact,← mul_assoc,retained_rate hγ]
  simp only [Function.comp_def,Jump.move,Rate.pair_target,after] at hv
  exact hv

theorem cut_drift (hf : Continuous f) (hg : Continuous g) (hi : Integrable f)
    (hj : Integrable g) (he : GoodCut b ε) (hγ : VerySoft γ) :
    ∀ᵐ v ∂volume, Integrable (drift γ f g ε v) (angleMeasure b) ∧
      (∫ s, drift γ f g ε v s ∂angleMeasure b) = Q (cutoff b γ ε) f g v := by
  filter_upwards [cutImpact_int hi hj he hγ] with v hv
  have hm := cutImpact_meas hf hg ε v
  have ht := (impact_integrable b γ v hm).mpr hv
  have hd := ht.integral_prod_right
  have hu := impact_integral b γ v hm
  rw [integral_prod_symm _ ht,integral_prod _ hv] at hu
  simp_rw [cutImpact_draw f g γ ε v] at hd hu
  refine ⟨hd,hu.trans ?_⟩
  simp only [cutImpact,← mul_assoc,retained_rate hγ,Q_eq,product]

end Appendix

end FengWangKac.Boltzmann
