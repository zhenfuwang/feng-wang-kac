import FengWangKac.BoltzmannHSUMoment
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Volume distortion for changes of collision partner -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

open Measure Module

variable {F : Velocity → Velocity} {S V : Set Velocity}

theorem distortion_image (hL : 0 ≤ L) (hF : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ L*dist x y) :
    volume (F '' S) ≤ ENNReal.ofReal (L^3) * volume S := by
  have h : LipschitzOnWith L.toNNReal F S :=
    LipschitzOnWith.of_dist_le_mul (by simpa only [Real.coe_toNNReal _ hL] using hF)
  have h' := h.hausdorffMeasure_image_le (show 0 ≤ (finrank ℝ Velocity : ℝ) by positivity)
  let ν : Measure Velocity := μH[finrank ℝ Velocity]
  rw [isAddLeftInvariant_eq_smul (volume : Measure Velocity) ν,
    Measure.smul_apply, Measure.smul_apply, ENNReal.ofReal_pow hL]
  simp only [ENNReal.smul_def,smul_eq_mul]
  rw [mul_left_comm]
  apply mul_le_mul_left'
  have hd : finrank ℝ Velocity = 3 := by simp [Velocity]
  unfold ν
  simpa only [ENNReal.rpow_natCast,ENNReal.coe_nnreal_eq,Real.coe_toNNReal _ hL,hd] using h'

theorem distortion_preimage (hL : 0 ≤ L)
    (hF : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ L * dist (F x) (F y)) (V : Set Velocity) :
    volume ((F ⁻¹' V) ∩ S) ≤ ENNReal.ofReal (L^3) * volume V := by
  let U := F ⁻¹' V ∩ S
  have hi : InjOn F U := by
    intro x hx y hy h
    have hd := hF x hx.2 y hy.2
    rw [h,dist_self,mul_zero] at hd
    exact dist_le_zero.mp hd
  let G := Function.invFunOn F U
  have hG : LeftInvOn G F U := hi.leftInvOn_invFunOn
  have h' : ∀ x ∈ F '' U, ∀ y ∈ F '' U, dist (G x) (G y) ≤ L*dist x y := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hG hx,hG hy]
    exact hF x hx.2 y hy.2
  have hle := distortion_image hL h'
  rw [hG.image_image] at hle
  exact hle.trans (mul_le_mul_left' (measure_mono (image_subset_iff.mpr inter_subset_left)) _)

abbrev Encounter := Velocity × Direction
abbrev impacts : Measure Encounter := volume.prod surface

theorem distortion_map {H : Encounter → Velocity} {U : Set Encounter} (hL : 0 ≤ L)
    (hm : Measurable H) (hu : MeasurableSet U)
    (hi : ∀ σ : Direction, ∀ x : Velocity, (x,σ) ∈ U → ∀ y : Velocity, (y,σ) ∈ U →
      dist x y ≤ L * dist (H (x,σ)) (H (y,σ))) :
    (impacts.restrict U).map (fun p => (H p,p.2)) ≤ ENNReal.ofReal (L^3) • impacts := by
  let F := fun p : Encounter => (H p,p.2)
  have hf : Measurable F := hm.prodMk measurable_snd
  apply Measure.le_iff.mpr
  intro V hV
  rw [Measure.map_apply hf hV,Measure.restrict_apply (hf hV),Measure.smul_apply,smul_eq_mul,
    Measure.prod_apply_symm ((hf hV).inter hu),Measure.prod_apply_symm hV,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun σ => distortion_preimage (F := fun x => H (x,σ))
    (S := (fun x => (x,σ)) ⁻¹' U) hL (hi σ) ((fun y => (y,σ)) ⁻¹' V)

structure Cost (h : Encounter → ℝ) (b : ℝ) : Prop where
  meas : Measurable h
  pos : ∀ p, 0 ≤ h p
  int : Integrable h impacts
  bound : (∫ p, h p ∂impacts) ≤ b

theorem Cost.distort {h : Encounter → ℝ} {Φ : Encounter → Encounter} {U : Set Encounter}
    (hh : Cost h B) (hU : MeasurableSet U) (hΦ : Measurable Φ) (hL : 0 ≤ L)
    (hd : (impacts.restrict U).map Φ ≤ ENNReal.ofReal L • impacts) :
    Cost (U.indicator (h ∘ Φ)) (L * B) := by
  have hi := hh.int.smul_measure (c := ENNReal.ofReal L) ENNReal.ofReal_ne_top
  have hj : IntegrableOn (h ∘ Φ) U impacts :=
    (integrable_map_measure hh.meas.aestronglyMeasurable hΦ.aemeasurable).mp
      (hi.mono_measure hd)
  refine ⟨(hh.meas.comp hΦ).indicator hU,fun p =>
    indicator_nonneg (fun _ _ => hh.pos _) _,hj.integrable_indicator hU,?_⟩
  rw [integral_indicator hU]
  have he := integral_mono_measure hd (ae_of_all _ hh.pos) hi
  rw [integral_smul_measure, ENNReal.toReal_ofReal hL,smul_eq_mul,
    integral_map hΦ.aemeasurable hh.meas.aestronglyMeasurable] at he
  exact he.trans (mul_le_mul_of_nonneg_left hh.bound hL)

theorem Cost.add {h k : Encounter → ℝ} (hh : Cost h B) (hk : Cost k R) :
    Cost (fun p => h p + k p) (B+R) := by
  refine ⟨hh.meas.add hk.meas,fun _ => add_nonneg (hh.pos _) (hk.pos _),
    hh.int.add hk.int,?_⟩
  rw [integral_add hh.int hk.int]
  exact add_le_add hh.bound hk.bound

theorem Cost.mul {h : Encounter → ℝ} (hh : Cost h B) (hL : 0 ≤ L) :
    Cost (fun p => L * h p) (L*B) := by
  refine ⟨measurable_const.mul hh.meas,fun _ => mul_nonneg hL (hh.pos _),hh.int.const_mul L,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh.bound hL

end FengWangKac.Boltzmann.HSU
