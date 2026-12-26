import FengWangKac.SharpCommon
import FengWangKac.SharpCommonShift

/-! # Marginalization of signed densities under common translations -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Common

variable {n : ℕ} {F G : Configuration n → ℝ}

def assemble (hn : 1 ≤ n) (v : Velocity) (Y : Configuration (n-1)) :=
  joinBlocks (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn)))
    ((fun _ : Fin 1 => v),Y)

theorem fiber_ae (hn : 1 ≤ n) {q : Configuration n → Prop} (h : ∀ᵐ V ∂volume, q V) :
    ∀ᵐ v ∂volume, ∀ᵐ Y ∂volume, q (assemble hn v Y) := by
  let e : Fin 1 ⊕ Fin (n-1) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have he := (volume_preserving_funUnique (Fin 1) Velocity).symm _
  exact he.quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod ((measurePreserving_joinBlocks e).quasiMeasurePreserving.ae h))

theorem fiber_integrable (hn : 1 ≤ n) (h : Integrable F) :
    ∀ᵐ v ∂volume, Integrable (fun Y => F (assemble hn v Y)) := by
  let e : Fin 1 ⊕ Fin (n-1) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have he := (volume_preserving_funUnique (Fin 1) Velocity).symm _
  have hi := ((measurePreserving_joinBlocks e).integrable_comp_emb
    (joinBlocks e).measurableEmbedding).mpr h
  exact he.quasiMeasurePreserving.ae hi.prod_right_ae

theorem one_data (hn : 1 ≤ n) (h : Integrable F) :
    Integrable (oneVelocity hn F) ∧ (∫ v, oneVelocity hn F v) = ∫ V, F V := by
  let e : Fin 1 ⊕ Fin (n-1) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have he := (volume_preserving_funUnique (Fin 1) Velocity).symm _
  have hi := ((measurePreserving_joinBlocks e).integrable_comp_emb
    (joinBlocks e).measurableEmbedding).mpr h
  refine ⟨(he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
    hi.integral_prod_left,?_⟩
  exact (he.integral_comp' (marginalDensity hn F)).trans
    ((integral_prod _ hi).symm.trans ((measurePreserving_joinBlocks e).integral_comp' F))

theorem one_add (hn : 1 ≤ n) (h : Integrable F) (k : Integrable G) :
    oneVelocity hn (fun V => F V + G V) =ᵐ[volume]
      fun v => oneVelocity hn F v + oneVelocity hn G v := by
  filter_upwards [fiber_integrable hn h,fiber_integrable hn k] with v hv hv'
  exact integral_add hv hv'

theorem one_scale (hn : 1 ≤ n) (F : Configuration n → ℝ) (a : ℝ) :
    oneVelocity hn (fun V => a * F V) = fun v => a * oneVelocity hn F v := by
  funext v
  exact integral_const_mul a (fun Y => F (assemble hn v Y))

theorem one_mono (hn : 1 ≤ n) (h : Integrable F) (k : Integrable G)
    (hle : F ≤ᵐ[volume] G) : oneVelocity hn F ≤ᵐ[volume] oneVelocity hn G := by
  filter_upwards [fiber_integrable hn h,fiber_integrable hn k,fiber_ae hn hle] with v hv hv' he
  exact integral_mono_ae hv hv' he

theorem assemble_shift (hn : 1 ≤ n) (w v : Velocity) (Y : Configuration (n-1)) :
    shift w (assemble hn v Y) = assemble hn (v + w) (shift w Y) := by
  let e : Fin 1 ⊕ Fin (n-1) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  unfold assemble
  rw [shift_apply,joinBlocks_apply,joinBlocks_apply]
  cases j <;> rfl

theorem one_shift (hn : 1 ≤ n) (F : Configuration n → ℝ) (w v : Velocity) :
    oneVelocity hn (F ∘ shift w) v = oneVelocity hn F (v + w) := by
  change (∫ Y, F (shift w (assemble hn v Y))) = _
  simp_rw [assemble_shift]
  exact (shift_mp w).integral_comp' (fun Y => F (assemble hn (v+w) Y))

end FengWangKac.Sharp.Common
