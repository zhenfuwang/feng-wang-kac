import FengWangKac.LargeNumbersPivot
import FengWangKac.ParticleScoreUnique

/-! # Extending a marginal vector identity to unbounded tests -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}

variable {U : Configuration (N+1) → Velocity}

def fiber (i : Fin (N+1)) (U : Configuration (N+1) → Velocity) (v : Velocity) :=
  ∫ W, U (insertVelocity i v W)

theorem fiber_int (i : Fin (N+1)) (hi : Integrable U) : Integrable (fiber i U) := by
  have he := (volume_preserving_piFinSuccAbove (fun _ => Velocity) i).symm
  have ht := he.integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at ht
  exact ht.integral_prod_left

theorem fiber_pair (i : Fin (N+1)) (hi : Integrable U) (Y : Velocity → Velocity)
    (hy : Integrable (fun V => ⟪Y (V i),U V⟫_ℝ)) :
    Integrable (fun v => ⟪Y v,fiber i U v⟫_ℝ) ∧
    (∫ V, ⟪Y (V i),U V⟫_ℝ) = ∫ v, ⟪Y v,fiber i U v⟫_ℝ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) i).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => Velocity) i).symm
  let b (V) := ⟪Y (V i),U V⟫_ℝ
  have hx := he.integrable_comp_of_integrable hi
  have ht : Integrable (b ∘ e) := he.integrable_comp_of_integrable hy
  rw [Measure.volume_eq_prod] at hx ht
  have hu : (fun v => ∫ W, (b ∘ e) (v,W)) =ᵐ[volume] (fun v => ⟪Y v,fiber i U v⟫_ℝ) := by
    filter_upwards [hx.prod_right_ae] with v hv
    have hk (W : Configuration N) : e (v,W) i = v := insertVelocity_same i v W
    simp only [Function.comp_apply,b,hk]
    exact (innerSL ℝ (Y v)).integral_comp_comm hv
  refine ⟨ht.integral_prod_left.congr hu,(he.integral_comp' b).symm.trans ?_⟩
  rw [Measure.volume_eq_prod]
  exact (integral_prod _ ht).trans (integral_congr_ae hu)

theorem fiber_unique (i : Fin (N+1)) (hi : Integrable U) (hx : LocallyIntegrable X volume)
    (h : ∀ Y : Velocity → Velocity, ContDiff ℝ 1 Y → HasCompactSupport Y →
      Integrable (fun V => ⟪Y (V i),U V⟫_ℝ) ∧
      (∫ V, ⟪Y (V i),U V⟫_ℝ) = ∫ v, ⟪Y v,X v⟫_ℝ) :
    fiber i U =ᵐ[volume] X := by
  apply ae_eq_of_integral_contDiff_smul_eq (fiber_int i hi).locallyIntegrable hx
  intro a ha hk
  apply ext_inner_left ℝ
  intro z
  let Y (v) := a v • z
  have hc : ContDiff ℝ 1 Y := (ha.of_le (by simp)).smul contDiff_const
  have hs : HasCompactSupport Y := hk.comp_left (g := fun s => s • z) (zero_smul _ _)
  obtain ⟨it,ht⟩ := h Y hc hs
  have hu := (fiber_pair i hi Y it).2.symm.trans ht
  have he (Z : Velocity → Velocity) (hz : LocallyIntegrable Z volume) :
      ⟪z,∫ v, a v • Z v⟫_ℝ = ∫ v, ⟪Y v,Z v⟫_ℝ := by
    have ia := hz.integrable_smul_left_of_hasCompactSupport ha.continuous hk
    have hb : ⟪z,∫ v, a v • Z v⟫_ℝ = ∫ v, ⟪z,a v • Z v⟫_ℝ :=
      ((innerSL ℝ z).integral_comp_comm ia).symm
    simp only [hb,Y,real_inner_smul_left,real_inner_smul_right]
  exact (he _ (fiber_int i hi).locallyIntegrable).trans (hu.trans (he X hx).symm)

theorem extend_pairing {U : Configuration N → Velocity}
    (i : Fin N) (hi : Integrable U) (hx : LocallyIntegrable X volume)
    (h : ∀ Y : Velocity → Velocity, ContDiff ℝ 1 Y → HasCompactSupport Y →
      Integrable (fun V => ⟪Y (V i),U V⟫_ℝ) ∧
      (∫ V, ⟪Y (V i),U V⟫_ℝ) = ∫ v, ⟪Y v,X v⟫_ℝ)
    (Y : Velocity → Velocity) (hy : Integrable (fun V => ⟪Y (V i),U V⟫_ℝ)) :
    Integrable (fun v => ⟪Y v,X v⟫_ℝ) ∧
    (∫ V, ⟪Y (V i),U V⟫_ℝ) = ∫ v, ⟪Y v,X v⟫_ℝ := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨it,ht⟩ := fiber_pair i hi Y hy
    have he := (fiber_unique i hi hx h).mono fun v hv => congrArg (fun a => ⟪Y v,a⟫_ℝ) hv
    exact ⟨it.congr he,ht.trans (integral_congr_ae he)⟩

end FengWangKac.Sharp.Balance
