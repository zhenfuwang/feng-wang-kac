import FengWangKac.BoltzmannHSUakRadial

/-! # An elementary bilinear inverse-square estimate for translated velocity factors -/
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

theorem cap_scalar (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < |r₀|) :
    x^2 * y^2 ≤ cap x r₀ + cap y r₀ + |r₀|^2 * (x^3 * y^3) := by
  rcases le_total 1 (|r₀|^2*x*y) with h|h
  · refine le_add_of_nonneg_of_le (add_nonneg (cap_nn _ _) (cap_nn _ _)) ?_
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ x^2*y^2) h).trans_eq (by ring)
  have hh : x^2*y^2 ≤ (|r₀|^4)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    have hi := pow_le_pow_left₀ (by positivity) h 2
    linarith only [hi]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rcases le_total x y with h'|h'
  · refine le_add_of_nonneg_of_le (cap_nn _ _) (le_min ?_ hh)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h' 2)
      (sq_nonneg _)).trans_eq (by ring)
  refine le_add_of_le_of_nonneg (le_min ?_ hh) (cap_nn _ _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h' 2)
    (sq_nonneg _)).trans_eq (by ring)

structure Third (f : Velocity → ℝ) (K : ℝ) : Prop where
  meas : Measurable f
  nn : ∀ v, 0 ≤ f v
  cube : Expected volume (fun v => f v ^ 3) K

theorem Third.ctl (hf : Third f K) : Fisher.Temporal.Dual.Control (fun v => f v ^ 3) K :=
  ⟨hf.meas.pow_const _,fun _ => pow_nonneg (hf.nn _) _,hf.cube⟩

set_option maxHeartbeats 440000 in
theorem Third.majorant (hf : Third f K) {U : Spin → Velocity} (hu : Continuous U) :
    Expected ((spinLaw (-2)).prod volume)
      (fun z => cap (f (z.2 + U z.1)) z.1.1) (surfaceCost*K) := by
  let P (z : Spin × Velocity) := cap (f z.2) z.1.1
  have hm : Measurable P :=
    cap_meas.comp ((hf.meas.comp measurable_snd).prodMk measurable_fst.fst)
  have hh : Expected (volume.prod (spinLaw (-2))) (fun z => P z.swap) (surfaceCost*K) := by
    refine Fisher.Temporal.joint (hm.comp measurable_swap)
      (fun z => cap_nn _ _) (hf.cube.scale surfaceCost_nn) (ae_of_all _ fun v => ?_)
    exact cap_spin (hf.nn v)
  have h : Expected ((spinLaw (-2)).prod volume) P (surfaceCost*K) := Fisher.Temporal.reverse hh
  have he : Expected (spinLaw (-2)) (fun x => ∫ v, P (x,v)) (surfaceCost*K) :=
    ⟨h.integrable.integral_prod_left,(integral_prod _ h.integrable).symm.trans_le h.le⟩
  have hc : Continuous (fun z : Spin × Velocity => (z.1,z.2 + U z.1)) := by fun_prop
  change Expected ((spinLaw (-2)).prod volume) (fun z => P (z.1,z.2 + U z.1)) (surfaceCost*K)
  refine Fisher.Temporal.joint (hm.comp hc.measurable) (fun _ => cap_nn _ _) he ?_
  filter_upwards [h.integrable.prod_right_ae] with x hx
  exact ⟨hx.comp_add_right _,(integral_add_right_eq_self (fun v => P (x,v)) _).le⟩

def pairCost (K M R : ℝ) := surfaceCost*K + surfaceCost*M + R

theorem Third.pair (hf : Third f K) (hg : Third g M)
    {U V : Spin → Velocity} (hu : Continuous U) (hv : Continuous V)
    (hc : Expected ((spinLaw (-2)).prod volume)
      (fun z => |z.1.1|^2 * (f (z.2+U z.1)^3 * g (z.2+V z.1)^3)) R) :
    Expected ((spinLaw (-2)).prod volume)
      (fun z => f (z.2+U z.1)^2 * g (z.2+V z.1)^2) (pairCost K M R) := by
  have hm := hf.meas
  have hn := hg.meas
  refine (((hf.majorant hu).add (hg.majorant hv)).add hc).mono_ae (by fun_prop)
    (ae_of_all _ fun _ => by positivity) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos (-2))] with z hz
  exact cap_scalar (hf.nn _) (hg.nn _) (abs_pos.mpr hz.ne')

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
