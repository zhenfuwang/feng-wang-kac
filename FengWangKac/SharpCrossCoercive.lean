import FengWangKac.SharpCrossResponse
import FengWangKac.SharpCrossIntegral

/-! # The one-velocity part of the first marginal action is coercive up to entropy -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}
open Balance

variable {a b : ℝ}

def firstAction (g f : Velocity → ℝ) :=
  ∫ v, cost (First.phi g f) v * (g v + f v)

theorem firstAction_nonneg (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) : 0 ≤ firstAction g f :=
  integral_nonneg fun v => mul_nonneg (metricSq_nonneg _ _) (add_nonneg (hg v) (hf v).le)

theorem coercive (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f)
    (hb : Integrable (fun v => bracket v^8 * g v)) (hd : 0 < d) (hd' : 2*d ≤ 1)
    (hc : 0 < c) (ht : Common.Tail (g+f) c Q) (hh : Hardy (g+f) I)
    (ha : LandauAnisotropicBounds f b a) (hx : 2 * √(2*d) * nearCost c Q I ≤ a/2) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    a/2 * firstAction g f - mixedCost d G l L c Q * √(First.entropy g f) * √D ≤
      localForm μ (g+f) (First.phi g f) := by
  intro μ
  obtain ⟨hi,hu⟩ := mixed_integral h t hg hf hd hd' hc ht hh
  obtain ⟨hj,he⟩ := response_identity h t hg hb hi
  have hq : a * firstAction g f ≤ ∫ w, landauQuadratic f w (First.phi g f w) * (g+f) w := by
    rw [firstAction,← integral_const_mul]
    refine integral_mono (t.cost_int.const_mul a) hj fun v => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (t.pos v) (h.profile.pos v).le)
    refine le_trans (le_of_eq ?_) (ha.lower v (First.phi g f v))
    rw [cost,metricSq,weight,div_eq_mul_inv]
    ring
  have hr := mul_le_mul_of_nonneg_right hx (firstAction_nonneg t.pos h.profile.pos)
  rw [← he] at hq
  have hw := (le_abs_self _).trans hu
  unfold firstAction at hr hq ⊢
  unfold μ
  linarith only [hr,hq,hw]

end FengWangKac.Sharp.Cross
