import FengWangKac.SharpBalanceMarginal

/-! # Identification of the shifted score under one-velocity tests -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}

theorem shifted_pair (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hs : ContDiff ℝ 1 g) (hb : Integrable (fun v => bracket v^8 * g v))
    (hm : Measurable Y) (hy : Integrable (fun v => ‖Y v‖^2 * g v)) (i : Fin N) :
    Integrable (fun V => ⟪shiftScore f A V i,Y (V i)⟫_ℝ * P V) ∧
    Integrable (fun v => ⟪First.phi g f v,Y v⟫_ℝ * (g v+f v)) ∧
    (∫ V, ⟪shiftScore f A V i,Y (V i)⟫_ℝ * P V) =
      ∫ v, ⟪First.phi g f v,Y v⟫_ℝ * (g v+f v) := by
  have hd := Skew.label_small h t hb (by decide : 2 ≤ 8) i
  obtain ⟨ma,ia⟩ := Skew.absolute_score_sq h.flux i h.int h.pair.nonneg h.meas (h.fisher i) hd
  have iy := (First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
    (hm.norm.pow_const _) hy i).1
  have my := hm.comp (show Measurable (fun V : Configuration N => V i) from measurable_pi_apply _)
  have ht := square_pair h.int h.pair.nonneg my.aemeasurable ma iy ia
  simp only [Function.comp_def] at ht
  obtain ⟨it,et⟩ := absolute_pair h t hs i ht
  have iu := score_weight h.flux t.int t.pos
    (Skew.bracket_small_power (by decide : 2 ≤ 8) t.int t.pos hb)
  have mt : Measurable (fun v => ⟪Y v,logGradient f v⟫_ℝ) := by
    have hc : Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    exact hc.measurable.comp (hm.prodMk h.flux.diff.continuous.measurable)
  have iv := square_pair t.int (ae_of_all volume t.pos) hm.aemeasurable
    h.flux.diff.continuous.aemeasurable hy iu
  obtain ⟨iw,ew⟩ := First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal mt iv i
  have e₁ (V) : ⟪shiftScore f A V i,Y (V i)⟫_ℝ * P V =
      ⟪Y (V i),A V i⟫_ℝ * P V - ⟪Y (V i),logGradient f (V i)⟫_ℝ * P V := by
    rw [real_inner_comm (Y (V i)) (shiftScore f A V i),shiftScore,Pi.sub_apply,productScore,
      inner_sub_right,sub_mul]
  have e₂ (v) : ⟪First.phi g f v,Y v⟫_ℝ * (g v+f v) =
      ⟪Y v,gradient g v⟫_ℝ - ⟪Y v,logGradient f v⟫_ℝ * g v := by
    rw [real_inner_comm (Y v) (First.phi g f v),mul_comm,← real_inner_smul_right,
      ← shifted_gradient (hs.differentiable le_rfl) h.diff t.pos h.profile.pos v,
      inner_sub_right,real_inner_smul_right,mul_comm (g v)]
  simp_rw [e₁,e₂]
  refine ⟨ht.sub' iw,it.sub' iv,?_⟩
  rw [integral_sub ht iw,integral_sub it iv,et,ew]

end FengWangKac.Sharp.Balance
