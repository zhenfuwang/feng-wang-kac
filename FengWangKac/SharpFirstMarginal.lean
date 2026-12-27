import FengWangKac.SharpFirstWeak
import FengWangKac.SharpSmoothTransferData

/-! # Unbounded measurable tests of any single label -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : Configuration n → ℝ} {g x : Velocity → ℝ}

theorem first_moment (hn : 1 ≤ n) (hi : Integrable P) (hp : 0 ≤ᵐ[volume] P)
    (hg : g =ᵐ[volume] oneVelocity hn P) (hm : Measurable x)
    (hx : Integrable (fun v => x v * g v)) :
    Integrable (fun V => x (V (firstIndex hn)) * P V) := by
  let e : Fin 1 ⊕ Fin (n-1) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  let a := (MeasurableEquiv.funUnique (Fin 1) Velocity).symm
  let b := MeasurableEquiv.refl (Configuration (n-1))
  let E := (a.prodCongr b).trans (joinBlocks e)
  have hE : MeasurePreserving E := (((volume_preserving_funUnique (Fin 1) Velocity).symm _).prod
    (MeasurePreserving.id (volume : Measure (Configuration (n-1))))).trans
    (measurePreserving_joinBlocks e)
  have hu (z : Velocity × Configuration (n-1)) : E z = Common.assemble hn z.1 z.2 := rfl
  let X (V : Configuration n) := x (V (firstIndex hn)) * P V
  have hX : AEStronglyMeasurable X volume :=
    (hm.comp (show Measurable (fun V : Configuration n => V (firstIndex hn)) by fun_prop)).aestronglyMeasurable.mul hi.aestronglyMeasurable
  refine (hE.integrable_comp_emb E.measurableEmbedding).mp ?_
  refine (integrable_prod_iff (hX.comp_quasiMeasurePreserving hE.quasiMeasurePreserving)).mpr
    ⟨?_,hx.norm.congr ?_⟩
  · filter_upwards [Common.fiber_integrable hn hi] with v hv
    simp only [Function.comp_apply,hu,X,firstIndex_assemble]
    exact hv.const_mul _
  · filter_upwards [hg,Common.fiber_ae hn hp] with v h₁ h₂
    rw [h₁,norm_mul]
    have h₃ : 0 ≤ oneVelocity hn P v := integral_nonneg_of_ae h₂
    rw [Real.norm_of_nonneg h₃]
    change ‖x v‖ * (∫ Y, P (Common.assemble hn v Y)) =
      ∫ Y, ‖X (E (v,Y))‖
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [h₂] with Y hy
    simp only [hu,X,firstIndex_assemble,norm_mul,Real.norm_of_nonneg hy]

theorem label_moment (hn : 1 ≤ n) (hi : Integrable P) (hp : 0 ≤ᵐ[volume] P)
    (he : ExchangeableDensity P) (hg : g =ᵐ[volume] oneVelocity hn P)
    (hm : Measurable x) (hx : Integrable (fun v => x v * g v)) (i : Fin n) :
    Integrable (fun V => x (V i) * P V) ∧
    (∫ V, x (V i) * P V) = ∫ v, x v * g v := by
  let σ := Equiv.swap (firstIndex hn) i
  let E := MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl Velocity)
  have hE := volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl Velocity)
    (MeasurePreserving.id volume)
  let X (V : Configuration n) := x (V (firstIndex hn)) * P V
  have hu : Integrable X := first_moment hn hi hp hg hm hx
  have hw : (fun V => x (V i) * P V) =ᵐ[volume] X ∘ E := by
    filter_upwards [he σ] with V hv
    change x (V i) * P V = x (V (σ (firstIndex hn))) * P (V ∘ σ)
    rw [hv,show σ (firstIndex hn) = i from Equiv.swap_apply_left _ _]
  refine ⟨((hE.integrable_comp_emb E.measurableEmbedding).mpr hu).congr hw.symm,?_⟩
  refine (integral_congr_ae hw).trans ((hE.integral_comp' X).trans
    ((oneVelocity_test hn hu).symm.trans ?_))
  apply integral_congr_ae
  filter_upwards [hg] with v hv
  rw [hv]

end FengWangKac.Sharp.First
