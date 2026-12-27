import FengWangKac.SharpDualScoreLimit
import FengWangKac.SharpDualDivIntegral

/-! # Integration by parts with a measurable coefficient in the passive sample -/

noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux.Split

variable {N n m : ℕ} {e : Split N n m} {ε G H : ℝ} {f : Velocity → ℝ}
  {P : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {q : Configuration n → AffineMode} {z : AffineMode} {w : Configuration n → ℝ}

theorem TestData.scalar_regular (h : TestData e P (shiftScore f A) q)
    (hε : 0 < ε) (hx : FluxBounds f G H) (ha : HasWeakScore P A)
    (hi : Integrable (fun V => divMajor e f q V * P V))
    (hm : Measurable w) (hw : ∀ X, |w X| ≤ ‖q X‖) (hz : ‖z‖ = 1) :
    |∫ V, scalarTest e P (shiftScore f A) z w ε V| ≤ ∫ V, divMajor e f q V * P V := by
  let d (V) := w (passive e V) * component e P f A ε z V
  let b := scalarTest e P (shiftScore f A) z w ε
  have hd : AEStronglyMeasurable d volume :=
    (hm.comp (passive_smooth e).continuous.measurable).aestronglyMeasurable.mul
      (component_integrable e hε hx ha h.int z).aestronglyMeasurable
  have hb : Integrable b := h.scalar_int hε.le hm hw hz
  have ht : ∀ᵐ V ∂volume, ‖b V - d V‖ ≤ divMajor e f q V * P V := by
    filter_upwards [h.pos,h.ell_pos] with V hp he
    have hv : b V - d V =
        -(w (passive e V) * groupDivergence f ε (active e V) z) * P V := by
      unfold b d scalarTest component
      ring
    rw [hv,norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (divMajor_bound hε.le V he hw hz f) hp
  have hd' : Integrable d := by
    have hu : Integrable (fun V => b V - d V) := hi.mono' (hb.aestronglyMeasurable.sub hd) ht
    refine (hb.sub hu).congr (ae_of_all _ fun V => ?_)
    exact sub_sub_cancel (b V) (d V)
  have he : (∫ V, d V) = 0 := component_zero e hε hx ha h.int z w hd'
  have hv := norm_integral_le_of_norm_le hi ht
  rw [integral_sub hb hd',he,sub_zero,Real.norm_eq_abs] at hv
  exact hv

theorem TestData.scalar_ibp (h : TestData e P (shiftScore f A) q)
    (hx : FluxBounds f G H) (ha : HasWeakScore P A)
    (hi : Integrable (fun V => divMajor e f q V * P V))
    (hm : Measurable w) (hw : ∀ X, |w X| ≤ ‖q X‖) (hz : ‖z‖ = 1) :
    |∫ V, scalarTest e P (shiftScore f A) z w 0 V| ≤ ∫ V, divMajor e f q V * P V := by
  refine le_of_tendsto (h.scalar_limit hm hw hz).abs ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  exact h.scalar_regular hε hx ha hi hm hw hz

end FengWangKac.Sharp.DualFlux.Split
