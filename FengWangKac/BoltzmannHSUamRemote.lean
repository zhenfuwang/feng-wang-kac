import FengWangKac.BoltzmannHSUamPrice

/-! # One-sided angular loss for large relative velocities -/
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

open TimeScore

def remoteLoss (ψ h : Velocity → ℝ) (δ : ℝ) (e : Event) :=
  remote δ (relative (before e)) * (max 0 (-difference h e) * ψ (before e).1)

theorem remoteLoss_meas (ha : Measurable ψ) (hf : Measurable h) (δ : ℝ) :
    Measurable (remoteLoss ψ h δ) :=
  ((remote_meas _).comp ((show Measurable relative by unfold relative; fun_prop).comp
    measurable_fst)).mul ((measurable_const.max (difference_meas hf).neg).mul
      (ha.comp measurable_fst.fst))

theorem remoteLoss_nn (ha : ∀ v, 0 ≤ ψ v) (h : Velocity → ℝ) (δ : ℝ) (e : Event) :
    0 ≤ remoteLoss ψ h δ e :=
  mul_nonneg (remote_nn _ _) (mul_nonneg (le_max_left _ _) (ha _))

theorem loss_scalar (hx : 0 ≤ x) (hz : 0 ≤ z) (hH : 1 ≤ H) :
    max 0 (-(y^2-x^2)) * z ≤ 2/H * (|y-x| * (H*z*x)) := by
  have h₀ : 0 < H := zero_lt_one.trans_le hH
  have hk := mul_le_mul_of_nonneg_left (neg_le_abs (y-x)) hx
  have he : max 0 (-(y^2-x^2)) ≤ 2 * (|y-x| * x) :=
    max_le (by positivity) (by linarith only [hk,sq_nonneg (y-x)])
  exact (mul_le_mul_of_nonneg_right he hz).trans_eq (by field_simp)

theorem Low.loss (ha : Low ψ h δ K) (hf : LogSlice h c C a A L)
    (hγ : VerySoft γ) (hi : information h ≤ H) (hH : 1 ≤ H) (hs : FoldAngle s) :
    Expected ((spinLaw γ).prod volume)
      (fun z => remoteLoss ψ h δ (eventAt z.2 s z.1)) (2*(2+K)*H*s) := by
  have h₀ : 0 < H := zero_lt_one.trans_le hH
  have hh := (ha.effort hf hγ hi hH s).scale (by positivity : 0 ≤ (2:ℝ)/H)
  have hm : Measurable (fun z : Spin × Velocity => eventAt z.2 s z.1) :=
    sample_measurable.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  refine (hh.trans (show _ ≤ 2*(2+K)*H*s from le_of_eq ?_)).mono_ae
    ((remoteLoss_meas ha.meas hf.continuous.measurable δ).comp hm)
    (ae_of_all _ fun z => remoteLoss_nn (fun v => (ha.range v).1) _ _ _) ?_
  · rw [abs_of_pos hs.1]; field_simp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  have hr (p : Pair) : rootPair h p ^ 2 = product h h p := by
    unfold rootPair product
    rw [mul_pow,root_sq hf.density,root_sq hf.density]
  have hw : before (eventAt z.2 s z.1) = orbit 0 z := by
    simp only [eventAt,Decay.fixFirst,before,draw_partner,orbit_zero]
  rw [remoteLoss,difference_eq _ _ _ hz,← orbitChange_eq,orbitChange,← hr,← hr,hw]
  have he := loss_scalar (y := rootPair h (orbit s z))
    (rootPair_pos hf.density (orbit 0 z)).le (ha.range (orbit 0 z).1).1 hH
  refine (mul_le_mul_of_nonneg_left he (remote_nn _ _)).trans_eq ?_
  simp only [angularEffort,factorAt,indicator,rootTest,rootPair,orbit_zero]
  ring

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
