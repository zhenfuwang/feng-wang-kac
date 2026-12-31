import FengWangKac.BoltzmannHSUalPower

/-! # Time averages of the endpoint velocity norm control secants -/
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

def cost (b : Angular) (γ p : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  ∫ v, |flux b γ (u t) v| ^ p

def primitiveCost (b : Angular) (γ p : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, cost b γ p u r

theorem cost_meas (H : S.Limit φ u) (p : ℝ) :
    Measurable (cost b γ p u) :=
  (((flux_joint b γ H.joint).abs.pow_const p).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem cost_int (H : S.Limit φ u) (hs : 0 ≤ s)
    (h : ∀ r, 0 ≤ r → Expected volume (fun v => |flux b γ (u r) v| ^ p) K) (t : ℝ) :
    IntegrableOn (cost b γ p u) (Ioc s t) := by
  refine (integrableOn_const (C := K) measure_Ioc_lt_top.ne).mono'
    (cost_meas H p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hn : 0 ≤ cost b γ p u r := integral_nonneg fun _ => by positivity
  rw [Real.norm_of_nonneg hn]
  exact (h _ (hs.trans hr.1.le)).le

theorem secant_mean (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s < t)
    (hp : 1 ≤ p) (h : ∀ r, 0 ≤ r → Expected volume (fun v => |flux b γ (u r) v| ^ p) K) :
    Expected volume (fun v => |secant u s t v| ^ p)
      ((t-s)⁻¹ * ∫ r in Ioc s t, cost b γ p u r) := by
  have he : Expected (volume.restrict (Ioc s t)) (cost b γ p u) (∫ r in Ioc s t, cost b γ p u r) :=
    ⟨cost_int H hs h t,le_rfl⟩
  have hW := Fisher.Temporal.joint ((flux_joint b γ H.joint).abs.pow_const p)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) he
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
      ⟨(h _ (hs.trans hr.1.le)).integrable,le_rfl⟩)
  have hT : Expected volume (fun v => ∫ r in Ioc s t, |flux b γ (u r) v|^p)
      (∫ r in Ioc s t, cost b γ p u r) :=
    ⟨hW.integrable.integral_prod_right,
      (integral_prod_symm _ hW.integrable).symm.trans_le hW.le⟩
  have hm : Measurable (secant u s t) := measurable_const.mul
    ((H.density t (hs.trans ht.le)).measurable.sub (H.density s hs).measurable)
  refine (hT.scale (inv_nonneg.mpr (sub_nonneg.mpr ht.le))).mono_ae (hm.abs.pow_const _)
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [StrongLimit.mild_sub H hs ht.le,(StrongLimit.subinterval H hs ht.le).prod_left_ae,
    hW.integrable.prod_left_ae] with v hv hi hj
  rw [secant,hv]
  exact average_bound ht hp hi hj

theorem secant_budget (H : S.Limit φ u) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : 1 ≤ p) (h : ∀ r, 0 ≤ r → Expected volume (fun v => |flux b γ (u r) v| ^ p) K)
    (hd : t ≠ s) :
    Expected volume (fun v => |secant u s t v| ^ p)
      (_root_.slope (primitiveCost b γ p u) s t) := by
  have hc (r s) (hr : 0 ≤ r) (ht : r ≤ s) :
      IntervalIntegrable (cost b γ p u) volume r s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (cost_int H hr h _)
  have he (r s) (hr : 0 ≤ r) (ht : r < s) :
      _root_.slope (primitiveCost b γ p u) r s = (s-r)⁻¹ * ∫ t in Ioc r s, cost b γ p u t := by
    rw [slope_def_field,primitiveCost,primitiveCost,
      ← intervalIntegral.integral_add_adjacent_intervals (hc 0 r le_rfl hr) (hc r s hr ht.le),
      add_sub_cancel_left,intervalIntegral.integral_of_le ht.le,inv_mul_eq_div]
  rcases hd.lt_or_gt with h'|h'
  · rw [secant_swap,slope_comm,he t s ht h']
    exact secant_mean H ht h' hp h
  rw [he s t hs h']
  exact secant_mean H hs h' hp h

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
