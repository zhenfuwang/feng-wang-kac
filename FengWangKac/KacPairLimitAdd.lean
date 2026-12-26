import FengWangKac.ParticleMollifierBound

/-!
# Adding spatial limits

The two terms in the localized entropy production can be combined
without losing the uniform bound on absolute integrals.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology

namespace FengWangKac.ParticleIntegralLimit

variable {N : ℕ} {f g : ℕ → Configuration N → ℝ}
  {u v : Configuration N → ℝ} {B C : ℝ}

theorem mono (h : ParticleIntegralLimit f u B) (hle : B ≤ C) :
    ParticleIntegralLimit f u C :=
  ⟨h.integrable,h.integrable_limit,fun n => (h.integral_abs_le n).trans hle,
    h.tendsto_abs_sub,h.tendsto⟩

theorem add (hf : ParticleIntegralLimit f u B) (hg : ParticleIntegralLimit g v C) :
    ParticleIntegralLimit (fun n V => f n V + g n V) (fun V => u V + v V) (B + C) := by
  have hi (n : ℕ) := (hf.integrable n).add (hg.integrable n)
  have hj := hf.integrable_limit.add hg.integrable_limit
  refine ⟨hi,hj,fun n => ?_,?_,?_⟩
  · refine (integral_mono (hi n).abs ((hf.integrable n).abs.add (hg.integrable n).abs)
      (fun V => abs_add_le _ _)).trans ?_
    rw [integral_add' (hf.integrable n).abs (hg.integrable n).abs]
    exact add_le_add (hf.integral_abs_le n) (hg.integral_abs_le n)
  · have he := hf.tendsto_abs_sub.add hg.tendsto_abs_sub
    rw [add_zero] at he
    refine squeeze_zero (fun n => integral_nonneg fun V => abs_nonneg _) (fun n => ?_) he
    have h₁ := ((hf.integrable n).sub hf.integrable_limit).abs
    have h₂ := ((hg.integrable n).sub hg.integrable_limit).abs
    refine (integral_mono ((hi n).sub hj).abs (h₁.add h₂) ?_).trans_eq (integral_add' h₁ h₂)
    intro V
    change |f n V + g n V - (u V + v V)| ≤ |f n V - u V| + |g n V - v V|
    rw [add_sub_add_comm]
    exact abs_add_le _ _
  · rw [integral_add hf.integrable_limit hg.integrable_limit]
    apply (hf.tendsto.add hg.tendsto).congr
    intro n
    exact (integral_add (hf.integrable n) (hg.integrable n)).symm

end FengWangKac.ParticleIntegralLimit
