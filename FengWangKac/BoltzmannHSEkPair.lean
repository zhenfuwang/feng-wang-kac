import FengWangKac.BoltzmannHSEkRadial

/-! # Integrated costs for incoming and outgoing tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Temporal
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.ClassicalUpgrade

variable {v w z : Velocity} {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {B C D I K L M T a c A s t r γ ν₀ l Λ : ℝ}
variable {β : ℝ → ℝ} {b : Angular} {X : Spin}

namespace Dual

theorem matrix (h : Control g M) {P : Spin × Velocity → ℝ} (hk : 0 ≤ K)
    (hm : Measurable P) (hn : ∀ p, 0 ≤ P p)
    (hp : ∀ v, Expected (spinLaw γ) (fun x => P (x,v)) K) :
    Expected ((spinLaw γ).prod volume) (fun p => g p.2 * P p) (K*M) := by
  have hh : Expected (volume.prod (spinLaw γ))
      (fun p => g p.1 * P p.swap) (K*M) := by
    refine joint ((h.meas.comp measurable_fst).mul (hm.comp measurable_swap))
      (fun p => mul_nonneg (h.nn _) (hn _)) (h.avg.scale hk) (ae_of_all _ fun v => ?_)
    rw [mul_comm]
    exact (hp v).scale (h.nn v)
  exact reverse hh

theorem rebase {P : Spin × Velocity → ℝ} (hm : Measurable P)
    (hn : ∀ p, 0 ≤ P p) (h : Expected ((spinLaw γ).prod volume) P K) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (fun p => P (p.1,p.2 + kick s p.1)) K := by
  have he : Expected (spinLaw γ) (fun x => ∫ v, P (x,v)) K :=
    ⟨h.integrable.integral_prod_left,(integral_prod _ h.integrable).symm.trans_le h.le⟩
  have hc : Continuous (fun p : Spin × Velocity => (p.1,p.2 + kick s p.1)) := by fun_prop
  refine joint (hm.comp hc.measurable) (fun p => hn _) he ?_
  filter_upwards [h.integrable.prod_right_ae] with x hx
  exact ⟨hx.comp_add_right _,(integral_add_right_eq_self (fun v => P (x,v)) _).le⟩

theorem incoming (hf : Control f M) (hg : Control g K) (hγ : VerySoft γ)
    (hs : |s| ≤ π/2) :
    Expected ((spinLaw γ).prod volume) (fun p =>
      g p.2 * (undo γ p.1 * f (partner p.2 p.1 - kick s p.1))) (8*(2*M)*K) := by
  have hc : Continuous (fun p : Spin × Velocity => partner p.2 p.1 - kick s p.1) := by fun_prop
  have hM := hf.nonneg
  exact matrix hg (P := fun p => undo γ p.1 * f (partner p.2 p.1 - kick s p.1))
    (by positivity) (((undo_meas γ).comp measurable_fst).mul (hf.meas.comp hc.measurable))
    (fun p => mul_nonneg (undo_nn _ _) (hf.nn _)) (displaced hf hγ hs)

theorem outgoing (hf : Control f M) (hγ : VerySoft γ) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (fun p =>
      f (p.2 + kick s p.1) * (undo γ p.1 * f (partner p.2 p.1 - kick s p.1))) (M*M) := by
  let P (p : Spin × Velocity) := undo γ p.1 * f (p.2 - spoke p.1 s)
  have hc : Continuous (fun p : Spin × Velocity => p.2 - spoke p.1 s) := by fun_prop
  have hm : Measurable P := ((undo_meas γ).comp measurable_fst).mul (hf.meas.comp hc.measurable)
  have hn (p : Spin × Velocity) : 0 ≤ P p := mul_nonneg (undo_nn _ _) (hf.nn _)
  have h := matrix hf hf.nonneg hm hn (fun v => baseline hf hγ v s)
  have hh := rebase ((hf.meas.comp measurable_snd).mul hm)
    (fun p => mul_nonneg (hf.nn _) (hn _)) h s
  have he (v : Velocity) (x : Spin) : v+kick s x-spoke x s = partner v x-kick s x := by
    unfold partner kick
    module
  simpa only [P,he] using hh

end Dual

end Fisher.Temporal
end FengWangKac.Boltzmann
