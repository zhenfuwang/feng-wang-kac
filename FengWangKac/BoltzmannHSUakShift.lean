import FengWangKac.BoltzmannHSUakBilinear

/-! # Bilinear incoming and outgoing estimates for angular transport -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

open Fisher.LocalCap

theorem Third.against (hf : Third f K) (hg : Third g M) (hs : |s| ≤ π/2) :
    Expected ((spinLaw (-2)).prod volume)
      (fun z => f z.2^2 * g (partner z.2 z.1 - kick s z.1)^2)
      (pairCost K M (8*(2*M)*K)) := by
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  have hu : Continuous (fun _ : Spin => (0 : Velocity)) := continuous_const
  have hv : Continuous (fun x : Spin => -spoke x 0 - kick s x) := by fun_prop
  have he (v : Velocity) (x : Spin) : v+(-spoke x 0-kick s x) = partner v x-kick s x := by
    unfold partner
    abel
  have hh := Fisher.Temporal.Dual.incoming hg.ctl hf.ctl h₂ hs
  have ha : Expected ((spinLaw (-2)).prod volume)
      (fun z => |z.1.1|^2 * (f (z.2+0)^3 * g (z.2+(-spoke z.1 0 - kick s z.1))^3))
      (8*(2*M)*K) := by
    simpa only [add_zero,he,undo,neg_neg,Real.rpow_two,mul_left_comm (f _ ^ 3)] using hh
  simpa only [add_zero,he] using hf.pair hg hu hv ha

theorem cross_outgoing (hf : Third f K) (hg : Third g M) (s : ℝ) :
    Expected ((spinLaw (-2)).prod volume)
      (fun z => f (z.2 + kick s z.1)^3 * (undo (-2) z.1 *
        g (partner z.2 z.1 - kick s z.1)^3)) (M*K) := by
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  let P (p : Spin × Velocity) := undo (-2) p.1 * g (p.2 - spoke p.1 s)^3
  have hc : Continuous (fun p : Spin × Velocity => p.2 - spoke p.1 s) := by fun_prop
  have hm : Measurable P :=
    ((undo_meas _).comp measurable_fst).mul (hg.ctl.meas.comp hc.measurable)
  have hn (p : Spin × Velocity) : 0 ≤ P p := mul_nonneg (undo_nn _ _) (hg.ctl.nn _)
  have h := matrix hf.ctl hg.ctl.nonneg hm hn (fun v => baseline hg.ctl h₂ v s)
  have hh := rebase ((hf.ctl.meas.comp measurable_snd).mul hm)
    (fun p => mul_nonneg (hf.ctl.nn _) (hn _)) h s
  have he (v : Velocity) (x : Spin) : v+kick s x-spoke x s = partner v x-kick s x := by
    unfold partner kick
    module
  simpa only [P,he] using hh

theorem Third.shifted (hf : Third f K) (hg : Third g M) (s : ℝ) :
    Expected ((spinLaw (-2)).prod volume)
      (fun z => f (z.2 + kick s z.1)^2 * g (partner z.2 z.1 - kick s z.1)^2)
      (pairCost K M (M*K)) := by
  have hu : Continuous (fun x => kick s x) := by fun_prop
  have hv : Continuous (fun x : Spin => -spoke x 0 - kick s x) := by fun_prop
  have he (v : Velocity) (x : Spin) : v+(-spoke x 0-kick s x) = partner v x-kick s x := by
    unfold partner
    abel
  have ha : Expected ((spinLaw (-2)).prod volume)
      (fun z => |z.1.1|^2 * (f (z.2+kick s z.1)^3 * g (z.2+(-spoke z.1 0 - kick s z.1))^3))
      (M*K) := by
    simpa only [he,undo,neg_neg,Real.rpow_two,mul_left_comm (f _ ^ 3)] using cross_outgoing hf hg s
  simpa only [he] using hf.pair hg hu hv ha

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
