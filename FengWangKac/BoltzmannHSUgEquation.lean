import FengWangKac.BoltzmannHSUgScale

/-! # Differentiation in time by quadratic remainder estimates -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
theorem from_quadratic (h : ∀ t ∈ I, |H t - H s - (t-s) * L| ≤ M * |t-s|^2) :
    HasDerivWithinAt H L I s := by
  refine hasDerivWithinAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)
  intro ε hε
  have hp : 0 < |M| + 1 := by positivity
  have he := Metric.ball_mem_nhds s (div_pos hε hp)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he] with t ht ht'
  simp only [Real.norm_eq_abs,smul_eq_mul]
  rw [Metric.mem_ball,Real.dist_eq,lt_div_iff₀ hp] at ht'
  have hi : M * |t-s| ≤ ε := by
    linarith only [ht',abs_nonneg (t-s),mul_le_mul_of_nonneg_right
      (le_abs_self M) (abs_nonneg (t-s))]
  exact (h t ht).trans (by rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_right hi (abs_nonneg _))

theorem Evolves.op (h : Evolves I u u') (g : Evolves I w₁ w₂) (hi : Convex ℝ I)
    (hu : Stable I u) (hv : Stable I u') (hw : Stable I w₁) (hz : Stable I w₂)
    (hb : b.Folded) (hγ : VerySoft γ) :
    Evolves I (op b γ u w₁) (op b γ u' w₁ + op b γ u w₂) := by
  obtain ⟨L,_,hL⟩ := hu.estimates 8 2
  obtain ⟨L',_,hL'⟩ := hv.estimates 8 2
  obtain ⟨M,_,hM⟩ := hw.estimates 8 2
  obtain ⟨M',_,hM'⟩ := hz.estimates 8 2
  obtain ⟨A,_,hA⟩ := hu.variation 8 2
  obtain ⟨B,_,hB⟩ := hw.variation 8 2
  obtain ⟨C,_,hC⟩ := h.taylor hi hv.variation 8 2
  obtain ⟨D,_,hD⟩ := g.taylor hi hz.variation 8 2
  intro s hs v
  refine from_quadratic (M := (C*M + L'*B + L*D)*Decay.price 4 b γ) ?_
  intro t ht
  have he := congrFun ((hL t ht).gap (hL s hs) (hM t ht) (hM s hs) hb hγ
    (k := 4) (by decide) (hA s hs t ht) (hB s hs t ht)) v
  rw [Pi.sub_apply,Pi.add_apply] at he
  have h₁ := (hA s hs t ht).gap_bound ((hL' s hs).scale (t-s))
    (hM t ht) (hM s hs) hb hγ (hC s hs t ht) (hB s hs t ht) v
  have h₂ := (hL s hs).gap_bound (hL s hs) (hB s hs t ht) ((hM' s hs).scale (t-s))
    hb hγ (hL s hs).trivial_gap (hD s hs t ht) v
  rw [scale_left,Pi.smul_apply,smul_eq_mul] at h₁
  rw [scale_right,Pi.smul_apply,smul_eq_mul] at h₂
  simp only [Spacetime.op,Pi.add_apply,he,mul_add,add_sub_add_comm]
  exact (abs_sum h₁ h₂).trans_eq (by ring)

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
