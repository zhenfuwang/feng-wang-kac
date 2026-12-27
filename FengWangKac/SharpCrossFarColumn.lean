import FengWangKac.SharpCrossFarIntegrable
import FengWangKac.SharpBalanceVariation

/-! # A far-field column is controlled by the shifted entropy -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

def columnCost (d G c Q : ℝ) := Balance.varCost c Q 1 * kernelCost d G

theorem far_column (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f) (hd : 0 < d)
    (hc : 0 < c) (ht : Common.Tail (g+f) c Q)
    (hi : Integrable (fun v => ‖First.phi g f v‖ * (g+f) v)) (v u : Velocity) :
    |∫ w, farInput d (g+f) (First.phi g f) v u w| ≤
      columnCost d G c Q * √(First.entropy g f) * ‖u‖ := by
  have hm := (hg.continuous.add hf.continuous).measurable
  have hu (w) : 0 ≤ (g+f) w := add_nonneg (t.pos w) (h.profile.pos w).le
  have hp : 0 ≤ kernelCost d G := by
    have := h.flux.gradient_nonneg
    unfold kernelCost
    positivity
  obtain ⟨hj,hb⟩ := Balance.variation_growth h t hm hc ht
    (kernel_measurable h.flux d v u) (by decide : 0 < 1)
    (mul_nonneg hp (norm_nonneg u)) (kernel_le h.flux hd v u)
  have hk := farInput_int hd hu hm t.cont hi v u
  have he := far_column_identity (hg.differentiable le_rfl) h.diff t.pos h.profile.pos d v u
  have hw := far_ibp (u := g-f) (hg.sub hf) d v u (by simp_rw [he]; exact hk.add'' hj)
  simp_rw [he] at hw
  rw [integral_add hk hj] at hw
  rw [eq_neg_of_add_eq_zero_left hw,abs_neg]
  exact hb.trans_eq (by unfold columnCost; ring)

end FengWangKac.Sharp.Cross
