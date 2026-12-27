import FengWangKac.SharpCrossFarIntegral
import FengWangKac.SharpCrossNearIntegral

/-! # The off-diagonal term in the first marginal action -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

theorem mixed_integral (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ 1 g) (hf : ContDiff ℝ 1 f) (hd : 0 < d) (hd' : 2*d ≤ 1)
    (hc : 0 < c) (ht : Common.Tail (g+f) c Q) (hh : Hardy (g+f) I) :
    let φ := First.phi g f
    Integrable (mixed f (g+f) φ) ∧
    |∫ z, mixed f (g+f) φ z| ≤
      2 * √(2*d) * nearCost c Q I * (∫ v, cost φ v * (g v + f v)) +
        mixedCost d G l L c Q * √(First.entropy g f) * √D := by
  intro φ
  have hm := (hg.continuous.add hf.continuous).measurable
  have hu (w) : 0 ≤ (g+f) w := add_nonneg (t.pos w) (h.profile.pos w).le
  obtain ⟨hi,ha⟩ := near_integral (s := g+f) hd hd' hm hu (fun v => (h.profile.pos v).le)
    hf.continuous.measurable (fun v => le_add_of_nonneg_left (t.pos v)) hc ht hh t.cont t.cost_int
  obtain ⟨hj,hb⟩ := far_integral h t hg hf hd hc ht
  rw [split d]
  refine ⟨hi.add hj,?_⟩
  simp only [Pi.add_apply]
  unfold φ
  rw [integral_add hi hj]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

end FengWangKac.Sharp.Cross
