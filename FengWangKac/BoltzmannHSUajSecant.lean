import FengWangKac.BoltzmannHSUaiFlux
import Mathlib.Analysis.Convex.Integral

/-! # Uniform power estimates for temporal secants -/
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

theorem average_bound (hs : s < t) (hp : 1 ≤ p) (hi : IntegrableOn Z (Ioc s t))
    (hj : IntegrableOn (fun r => |Z r|^p) (Ioc s t)) :
    |(t-s)⁻¹ * ∫ r in Ioc s t, Z r| ^ p ≤
      (t-s)⁻¹ * ∫ r in Ioc s t, |Z r| ^ p := by
  have hn : volume (Ioc s t) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)).ne'
  have hc : ContinuousOn (fun y : ℝ => y ^ p) (Ici 0) :=
    (Real.continuous_rpow_const (by linarith)).continuousOn
  have hh := (convexOn_rpow hp).map_set_average_le hc isClosed_Ici hn measure_Ioc_lt_top.ne
    (f := fun r => |Z r|) (ae_of_all _ fun r => mem_Ici.mpr (abs_nonneg (Z r))) hi.abs hj
  simp only [setAverage_eq,volume_real_Ioc_of_le hs.le,smul_eq_mul] at hh
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith : 0 ≤ p)) hh
  rw [abs_mul,abs_of_pos (inv_pos.mpr (sub_pos.mpr hs))]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr (sub_nonneg.mpr hs.le))

def secant (u : ℝ → Velocity → ℝ) (s t : ℝ) (v : Velocity) :=
  (t-s)⁻¹ * (u t v - u s v)

theorem secant_swap (u : ℝ → Velocity → ℝ) (s t : ℝ) :
    secant u s t = secant u t s := by
  funext v
  unfold secant
  rw [← neg_sub t s,← neg_sub (u t v) (u s v),inv_neg,neg_mul_neg]

theorem secant_int (H : S.Limit φ u) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (secant u s t) :=
  ((H.density t ht).integrable.sub (H.density s hs).integrable).const_mul _

theorem secant_ordered (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s < t)
    (hp : 1 ≤ p) (h : ∀ r, 0 ≤ r → Expected volume (fun v => |flux b γ (u r) v| ^ p) K) :
    Expected volume (fun v => |secant u s t v| ^ p) K := by
  have he : Expected (volume.restrict (Ioc s t)) (fun _ => K) ((t-s)*K) :=
    ⟨integrable_const _,by rw [setIntegral_const,volume_real_Ioc_of_le ht.le,smul_eq_mul]⟩
  have hW := Fisher.Temporal.joint ((flux_joint b γ H.joint).abs.pow_const p)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) he
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => h r (hs.trans hr.1.le))
  have hT : Expected volume (fun v => (t-s)⁻¹ * ∫ r in Ioc s t, |flux b γ (u r) v|^p) K := by
    have h₀ := hW.integrable.integral_prod_right
    refine ⟨h₀.const_mul _,?_⟩
    rw [integral_const_mul,← integral_prod_symm _ hW.integrable,
      inv_mul_le_iff₀ (sub_pos.mpr ht)]
    exact hW.le
  have hm : Measurable (secant u s t) := measurable_const.mul
    ((H.density t (hs.trans ht.le)).measurable.sub (H.density s hs).measurable)
  refine hT.mono_ae (hm.abs.pow_const _)
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [StrongLimit.mild_sub H hs ht.le,(StrongLimit.subinterval H hs ht.le).prod_left_ae,
    hW.integrable.prod_left_ae] with v hv hi hj
  rw [secant,hv]
  exact average_bound ht hp hi hj

theorem secant_power (H : S.Limit φ u) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : 1 ≤ p) (h : ∀ r, 0 ≤ r → Expected volume (fun v => |flux b γ (u r) v| ^ p) K)
    (hd : t ≠ s) :
    Expected volume (fun v => |secant u s t v| ^ p) K := by
  rcases hd.lt_or_gt with h'|h'
  · rw [secant_swap]
    exact secant_ordered H ht h' hp h
  exact secant_ordered H hs h' hp h

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
