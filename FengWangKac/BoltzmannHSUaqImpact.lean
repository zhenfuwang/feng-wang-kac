import FengWangKac.BoltzmannHSUaqShift

/-! # Absolute collision action on translated Lipschitz probes -/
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
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open Fluctuation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
structure Probe (ψ : Velocity → ℝ) (K : ℝ) : Prop where
  meas : Measurable ψ
  nonneg : 0 ≤ K
  bound : ∀ v w, |ψ v - ψ w| ≤ K * ‖v-w‖

theorem probe_kernel (n : ℕ) (hd : 0 < δ) :
    ∃ K, ∀ y, Probe (fun v => kernel (n+1) δ (y-v)) K := by
  obtain ⟨K,hK,h⟩ := kernel_lip n hd
  refine ⟨K,fun y => ⟨(kernel_smooth _ _).continuous.measurable.comp
    (measurable_const.sub measurable_id),hK.le,fun v w => ?_⟩⟩
  exact (h (y-v) (y-w)).trans_eq (by rw [show y-v-(y-w) = -(v-w) by abel,norm_neg])

theorem Tame.probe (hj : Tame n J) (ha : UnitTest ϕ) (hd : 0 < δ) :
    Probe (pull (kernel (n+1) δ) ϕ) (J * δ⁻¹ * shellMass n) := by
  have hJ := hj.pos
  have h₀ v w : pull (kernel (n+1) δ) ϕ v - pull (kernel (n+1) δ) ϕ w ≤
      J * δ⁻¹ * shellMass n * ‖v-w‖ := by
    exact (hj.response ha hd v w).trans
      ((mul_le_mul_of_nonneg_left ((smoothing_shell n hd).pull_range ha v).2
        (by positivity)).trans_eq (by ring))
  have hh := (smoothing_shell n hd).pull_range ha 0
  have hs := hh.1.trans hh.2
  refine ⟨(smoothing_kernel _ hd).pull_meas ha,by positivity,fun v w => ?_⟩
  refine abs_le.mpr ⟨?_,h₀ v w⟩
  have h₁ := h₀ w v
  rw [norm_sub_rev] at h₁
  linarith

def motion (h ψ : Velocity → ℝ) (e : Event) :=
  impact ψ e * product h h (before e)

theorem motion_meas (hm : Measurable h) (ha : Measurable ψ) :
    Measurable (motion h ψ) :=
  (impact_meas ha).mul ((hm.comp before_meas.fst).mul (hm.comp before_meas.snd))

theorem Probe.dominated (hp : Probe ψ K) (hh : Density h) (e : Event) :
    ‖motion h ψ e‖ ≤ K * displacement h e := by
  have hf : 0 ≤ product h h (before e) := mul_nonneg (hh.nonneg _) (hh.nonneg _)
  rw [motion,norm_mul,Real.norm_of_nonneg hf,Real.norm_eq_abs,displacement,← mul_assoc,
    norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (hp.bound _ _) hf

theorem Probe.expected (hp : Probe ψ K) (hh : Density h) (hγ : VerySoft γ)
    (hi : InverseBound h H) (hH : 0 ≤ H) (hb : FirstMoment b) :
    Expected (full b γ).law (fun e => ‖motion h ψ e‖) (K*((1+H)*moment b)) :=
  ((displacement_bound hh hγ hi hH hb).scale hp.nonneg).mono
    (motion_meas hh.measurable hp.meas).norm (fun _ => norm_nonneg _)
    (hp.dominated hh)

theorem Probe.bound_flow (hp : Probe ψ K) (hh : Density h) (hγ : VerySoft γ)
    (hi : InverseBound h H) (hH : 0 ≤ H) (hb : FirstMoment b) :
    ‖flow (full b γ) h ψ‖ ≤ K*((1+H)*moment b) :=
  (norm_integral_le_integral_norm (μ := (full b γ).law) (motion h ψ)).trans
    (hp.expected hh hγ hi hH hb).le

theorem Probe.integrable (hp : Probe ψ K) (hh : Density h) (hγ : VerySoft γ)
    (hi : InverseBound h H) (hH : 0 ≤ H) (hb : FirstMoment b) :
    Integrable (motion h ψ) (full b γ).law :=
  (integrable_norm_iff (motion_meas hh.measurable hp.meas).aestronglyMeasurable).mp
    (hp.expected hh hγ hi hH hb).integrable

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
