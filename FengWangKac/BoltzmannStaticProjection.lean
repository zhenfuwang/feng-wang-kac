import FengWangKac.BoltzmannStaticInputs
import FengWangKac.BoltzmannThermalTest

/-! # A one-sided estimate on the centered projection using only the rate bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

theorem excess_floor (hw : W.pair.Bounded L) (hf : PositiveDensity f) (p : Pair) :
    -L ≤ excess W f p := by
  have hi : Integrable (fun σ => W (p,σ)) surface := hw.integrable p
  unfold excess
  by_cases h : Integrable (fun σ => W (p,σ) * (gainRatio f (p,σ) - 1)) surface
  · have hu : (∫ σ, W (p,σ) ∂surface) ≤ L := hw.bound p
    refine le_trans (neg_le_neg hu) ?_
    rw [← integral_neg]
    refine integral_mono hi.neg h fun σ => ?_
    have hp := mul_nonneg (W.nonneg (p,σ)) (gainRatio_pos hf (p,σ)).le
    linarith
  rw [integral_undef h]
  exact neg_nonpos.mpr hw.nonneg

theorem projection_floor (hw : W.pair.Bounded L) (hf : PositiveDensity f) (v : Velocity) :
    -L ≤ projection W f v := by
  unfold projection
  by_cases h : Integrable (fun w => excess W f (v,w) * f w)
  · have he := integral_mono (hf.integrable.const_mul (-L)) h
      (fun w => mul_le_mul_of_nonneg_right (excess_floor hw hf (v,w)) (hf.pos w).le)
    rwa [integral_const_mul,hf.mass,mul_one] at he
  rw [integral_undef h]
  exact neg_nonpos.mpr hw.nonneg

theorem centered_projection (hw : W.pair.Bounded L) (hf : PositiveDensity f) :
    Integrable (projection W f) (velocityLaw f) ∧
    (∫ v, projection W f v ∂velocityLaw f) = 0 := by
  have hi := pairIntegrable_of_bounded hw hf.integrable
  rw [velocityLaw_integrable hf,velocityLaw_integral hf]
  exact ⟨hi.projection_integrable hf,hi.projection_mass hf⟩

theorem shifted_projection (hw : W.pair.Bounded L) (hf : PositiveDensity f) :
    Expected (velocityLaw f) (fun v => projection W f v + L) L := by
  haveI := velocityLaw_prob hf
  obtain ⟨hi,he⟩ := centered_projection hw hf
  refine ⟨hi.add (integrable_const _),?_⟩
  rw [integral_add hi (integrable_const _),he,integral_const,measureReal_univ_eq_one,
    one_smul,zero_add]

end Packets.Static

end FengWangKac.Boltzmann
