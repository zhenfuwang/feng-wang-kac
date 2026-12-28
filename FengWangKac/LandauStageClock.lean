import FengWangKac.LandauCutPiece
import FengWangKac.LocalLandauFiniteProfile

/-! # A smooth localization of a trajectory to its classical lifetime -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

/-- The clock is unchanged on a neighbourhood of the observed time interval. -/
theorem clock (hS : 0 < S) (hτ : S < τ) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧
      (∀ t, t ≤ S → P =ᶠ[𝓝 t] id) ∧ MapsTo P (Ioi 0) (Ioo 0 τ) := by
  let r := (τ-S)/3
  have hr : 0 < r := by unfold r; linarith
  let b := fun t : ℝ => smoothTransition ((t-(S+r))/r)
  have hb : ContDiff ℝ ∞ b := smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  refine ⟨fun t => (1-b t)*t+b t*S,
    ((contDiff_const.sub hb).mul contDiff_id).add (hb.mul contDiff_const),?_,?_⟩
  · intro t ht
    filter_upwards [gt_mem_nhds (show t < S+r by linarith)] with s hs
    have h : b s = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) hr.le)
    simp [h]
  · intro t ht
    change 0 < t at ht
    by_cases he : S+2*r ≤ t
    · have h : b t = 1 := smoothTransition.one_of_one_le
        ((le_div_iff₀ hr).mpr (by linarith))
      simpa [h] using (show S ∈ Ioo 0 τ from ⟨hS,hτ⟩)
    have ht' : t < τ := by unfold r at he; linarith
    have h₀ : 0 ≤ b t := smoothTransition.nonneg _
    have h₁ : 0 ≤ 1-b t := sub_nonneg.mpr (smoothTransition.le_one _)
    exact (convex_Ioo (0:ℝ) τ) ⟨ht,ht'⟩ ⟨hS,hτ⟩ h₁ h₀ (by ring)

end Stage

end Landau

end FengWangKac
