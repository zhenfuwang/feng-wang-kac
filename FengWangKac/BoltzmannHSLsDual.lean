import FengWangKac.BoltzmannHSLsUniform

/-! # A time-Lipschitz estimate in duality with any cubic test -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus
open Fisher.Temporal.Dual (Admissible)
variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem tested_flux (ht : 0 ≤ t) (hg : Admissible g) :
    Expected volume (fun v => |flux b γ (u t) v| * g v) (dualPrice b γ f) := by
  have hh := h.dual ht hg
  have hi : Integrable (fun x => g (before x).1 * difference (u t) x) (full b γ).law := by
    refine hh.integrable.mono' ((hg.meas.comp (show Measurable
      (fun x : Event => (before x).1) from measurable_fst.fst)).mul
      (difference_meas (h.density t ht).measurable)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hg.nn _),mul_comm]
  have he (v : Velocity) :
      ‖nested (full b γ) (fun x => g (before x).1 * difference (u t) x) v‖ =
        |flux b γ (u t) v| * g v := by
    rw [nested_test,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hg.nn _),mul_comm];rfl
  simp_rw [← he]
  refine ⟨(nested_int hi).norm,(nested_l1 hi).trans ?_⟩
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hg.nn _),mul_comm (g _)] using hh.le

theorem tested_gap (hs : 0 ≤ s) (ht : s ≤ t) (hg : Admissible g) :
    Expected volume (fun v => gap (u t) (u s) v * g v) (dualPrice b γ f * |t-s|) := by
  have hm := (flux_joint b γ h.joint).abs.mul (hg.meas.comp measurable_snd)
  have hh := Fisher.Temporal.interval (s := s) (t := t)
    (P := fun z => |flux b γ (u z.1) z.2| * g z.2) hm
    (fun _ => mul_nonneg (abs_nonneg _) (hg.nn _)) (fun r hr => tested_flux h
      (hs.trans (show r ∈ Icc s t from uIcc_of_le ht ▸ hr).1) hg)
  rw [abs_sub_comm] at hh
  have hv : Measurable (gap (u t) (u s)) :=
    ((h.density t (hs.trans ht)).measurable.sub (h.density s hs).measurable).abs
  refine hh.mono_ae (hv.mul hg.meas)
    (ae_of_all _ (fun _ => mul_nonneg (abs_nonneg _) (hg.nn _))) ?_
  filter_upwards [StrongLimit.mild_sub h hs ht] with v hv
  rw [gap,hv,uIoc_of_le ht,integral_mul_const]
  exact mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (hg.nn _)

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
