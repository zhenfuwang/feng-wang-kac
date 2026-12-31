import FengWangKac.BoltzmannHSUaoNear

/-! # One-sided control of short collision displacements -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}

structure Tame (n : ℕ) (J : ℝ) : Prop where
  pos : 0 < J
  change : ∀ ⦃δ : ℝ⦄, 0 < δ → ∀ v w : Velocity,
    kernel (n+1) δ v - kernel (n+1) δ w ≤ (J*δ⁻¹)*‖v-w‖ * shell n δ v

theorem tame_exists (n : ℕ) : ∃ J, Tame n J := by
  obtain ⟨J,hJ,h⟩ := one_sided n
  exact ⟨J,hJ,h⟩

theorem Tame.response {J : ℝ} (hj : Tame n J) (ha : UnitTest ϕ) (hd : 0 < δ)
    (v w : Velocity) :
    pull (kernel (n+1) δ) ϕ v - pull (kernel (n+1) δ) ϕ w ≤
      (J*δ⁻¹)*‖v-w‖ * pull (shell n δ) ϕ v := by
  have hg := smoothing_kernel (n+1) hd
  have he := (smoothing_shell n hd).pull_bound ha v
  rw [pull,pull,pull,← integral_sub (hg.pull_bound ha v).integrable
    (hg.pull_bound ha w).integrable,← integral_const_mul]
  refine integral_mono ((hg.pull_bound ha v).integrable.sub (hg.pull_bound ha w).integrable)
    (he.integrable.const_mul _) (fun y => ?_)
  have ht := hj.change hd (y-v) (y-w)
  rw [sub_sub_sub_cancel_left,norm_sub_rev] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (ha.range y).1]

def nearLoss (ψ h : Velocity → ℝ) (δ : ℝ) (e : Event) :=
  close δ (relative (before e)) *
    (max 0 (ψ (before e).1 - ψ (after e).1) * product h h (before e))

theorem nearLoss_meas (ha : Measurable ψ) (hf : Measurable h) (δ : ℝ) :
    Measurable (nearLoss ψ h δ) := by
  have hm : Measurable after := by
    rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
    exact measurable_fst.comp reversal.measurable
  exact ((close_meas _).comp ((show Measurable relative by unfold relative; fun_prop).comp
    measurable_fst)).mul
      ((measurable_const.max ((ha.comp measurable_fst.fst).sub (ha.comp hm.fst))).mul
        ((hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)))

theorem nearLoss_nn (hh : ∀ v, 0 ≤ h v) (ψ : Velocity → ℝ) (δ : ℝ) (e : Event) :
    0 ≤ nearLoss ψ h δ e :=
  mul_nonneg (close_nn _ _) (mul_nonneg (le_max_left _ _) (mul_nonneg (hh _) (hh _)))

theorem sample_before (z : Spin × Velocity) (s : ℝ) :
    before (eventAt z.2 s z.1) = orbit 0 z := by
  simp only [eventAt,Decay.fixFirst,before,draw_partner,orbit_zero]

theorem sample_shift (z : Spin × Velocity) (hz : 0 < z.1.1) (hs : FoldAngle s) :
    ‖(before (eventAt z.2 s z.1)).1 - (after (eventAt z.2 s z.1)).1‖ ≤
      s * speed (orbit 0 z) := by
  rw [TimeScore.orbit_speed]
  simp only [before,after,eventAt,Decay.fixFirst,draw_outgoing _ _ hz,
    sub_add_cancel_left,norm_neg]
  exact (hs.kick_le _).trans
    (mul_le_mul_of_nonneg_right (Real.sin_le hs.1.le) (abs_nonneg _))

theorem Tame.sample {J : ℝ} (hj : Tame n J) (ha : UnitTest ϕ)
    (hh : Density h) (hd : 0 < δ) (z : Spin × Velocity) (hz : 0 < z.1.1) (hs : FoldAngle s) :
    nearLoss (pull (kernel (n+1) δ) ϕ) h δ (eventAt z.2 s z.1) ≤
    (J*δ⁻¹*s) * influence (pull (shell n δ) ϕ) h δ (orbit 0 z) := by
  let e := eventAt z.2 s z.1
  have hp := hj.pos
  have hn := (smoothing_shell n hd).pull_range ha (before e).1
  have he := (hj.response ha hd (before e).1 (after e).1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sample_shift z hz hs)
      (by positivity)) hn.1)
  rw [← sample_before z s] at he ⊢
  have hc : 0 ≤ close δ (relative (before e)) := close_nn _ _
  have hu : 0 ≤ product h h (before e) := mul_nonneg (hh.nonneg _) (hh.nonneg _)
  have ht : 0 ≤ s := hs.1.le
  have h₀ : 0 ≤ (J*δ⁻¹)*(s * speed (before e))*pull (shell n δ) ϕ (before e).1 :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg ht (speed_nonneg _))) hn.1
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (max_le h₀ he) hu) hc).trans_eq
    (by simp only [e,influence,product]; ring)

theorem Tame.near {J : ℝ} (hj : Tame n J) (hf : LogSlice h c C a A L) (hγ : VerySoft γ)
    (hi : information h ≤ H) (hH : 1 ≤ H) (ha : UnitTest ϕ) (hd : Setup n δ ε)
    (hM : 0 ≤ M) (hm : ∀ y, ϕ y * spread (kernel (n+1) δ) h y ≤ M) (hs : FoldAngle s) :
    Expected ((spinLaw γ).prod volume)
      (fun z => nearLoss (pull (kernel (n+1) δ) ϕ) h δ (eventAt z.2 s z.1))
      (δ^(γ+3-ε) * nearPrice γ n M * J * H * s) := by
  have hp := hd.positive
  have h₀ := hj.pos
  have h₁ := hs.1
  have hh := density_slice hf
  have hx := (TimeScore.orbit_cost (near_price hf hγ hi hH ha hd hM hm) 0).scale
    (by positivity : 0 ≤ J*δ⁻¹*s)
  have hμ : Measurable (fun z : Spin × Velocity => eventAt z.2 s z.1) :=
    sample_measurable.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  have hp' := (smoothing_kernel (n+1) hp).pull_meas ha
  refine (hx.trans (show _ ≤ δ^(γ+3-ε) * nearPrice γ n M * J * H * s from
    le_of_eq (by field_simp))).mono_ae ((nearLoss_meas hp' hh.measurable δ).comp hμ)
    (ae_of_all _ fun z => nearLoss_nn hh.nonneg _ _ _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  exact hj.sample ha hh hp z hz hs

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
