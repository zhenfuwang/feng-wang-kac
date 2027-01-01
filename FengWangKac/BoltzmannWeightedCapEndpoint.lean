import FengWangKac.BoltzmannWeightedCapRemove

/-! # Endpoint Riesz estimates with all polynomial velocity weights -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

open Clipped

/-- No loss in the Riesz exponent is required to accommodate a polynomial
weight. The constants are independent of the velocity center and the slice's
individual regularity bounds. -/
theorem endpoint (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1) (K B : ℝ) :
    ∃ N : ℕ, ∀ I > (0:ℝ), ∀ M > (0:ℝ), ∃ R > (0:ℝ),
      ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun v => f v^3) B → information f ≤ K →
      PowerWeight.info N f ≤ I → Expected volume (Relaxation.weight (j₀+1) f) M →
      ∀ x, Expected volume (potential j₀ (FisherAt f) x ν₀)
        (R*(1+PowerWeight.Retained.diss (j₀+21) b γ f)) ∧
      Expected volume (potential j₀ f x (2+ν₀))
        (R*(1+PowerWeight.Retained.diss (j₀+21) b γ f)) := by
  obtain ⟨L₀,A₀,hA,R,hR,h⟩ := fisher_stacks j₀ hb hu K B
  obtain ⟨U,hU,hcut⟩ := cutoff_exists
  have hν := hb.exponent.1
  let c₀ := (slack ((2+ν₀)/2))⁻¹
  have hc : 0 < c₀ := inv_pos.mpr (slack_pos (by linarith))
  have ha := zero_lt_one.trans_le hA
  refine ⟨j₀+L₀,?_⟩
  intro I hI M hM
  let J := A₀*(3^(j₀+L₀) * I) + 2^ν₀ * R
  let J' := c₀*(U*(3^j₀*M) + c₀*J)
  have hJ : 0 < J := by unfold J; positivity
  have hJ' : 0 < J' := by unfold J'; positivity
  refine ⟨(2^j₀*J + I) + (2^j₀*J' + M),by positivity,?_⟩
  intro γ c C a A L f hγ hf hk hB hi h₁ h₂ x
  obtain ⟨g,hg⟩ := hcut x
  let Z := 1 + PowerWeight.Retained.diss (j₀+21) b γ f
  have hZ : 1 ≤ Z :=
    le_add_of_nonneg_right (PowerWeight.Retained.diss_nonneg _ _ _ hf.density)
  have hz := zero_lt_one.trans_le hZ
  have hx := bracket_pos x
  let s := (A₀*bracket x^L₀)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have h₃ (i : ℕ) :
      bracket x^j₀ * total (trim x (FisherAt f)) x ν₀ (scale s i) ≤ J*Z := by
    refine (local_fisher j₀ hν hu hf hA h₁ (h hγ hf hk hB hi x i)).trans ?_
    unfold J
    rw [add_mul,mul_assoc ((2:ℝ)^ν₀)]
    exact add_le_add (le_mul_of_one_le_right (by positivity) hZ) le_rfl
  have h₄ (i : ℕ) :
      bracket x^j₀ * total (unit x f) x (2+ν₀) (scale s i) ≤ J'*Z := by
    refine (local_mass j₀ hg hν hu hf (scale_pos hs i) h₂ (h₃ i)).trans ?_
    unfold J'
    rw [mul_assoc c₀ _ Z,add_mul _ (c₀*J) Z,mul_assoc c₀ J]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_right (by positivity) hZ) le_rfl) hc.le
  constructor
  · have he := recover j₀ (by omega : j₀ ≤ 2*(j₀+L₀+1)) (fisherAt_pos hf.density)
      (fisherAt_meas hf) (weighted_score _ hf h₁) (trim_nn (fisherAt_pos hf.density) x)
      (trim_int (fisherAt_int hf) x) (fun v hv =>
        indicator_of_mem (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hv) _)
      hν hs h₃
    refine he.trans ?_
    change _ ≤ _ * Z
    rw [add_mul _ (2^j₀*J' + M) Z,add_mul _ I Z,mul_assoc ((2:ℝ)^j₀) J Z]
    exact le_add_of_le_of_nonneg (add_le_add le_rfl
      (le_mul_of_one_le_right hI.le hZ)) (by positivity)
  have hn := fun v => (hf.density.pos v).le
  have he := recover j₀ (Nat.le_succ _) hn hf.continuous.measurable h₂
    (unit_nn hn x) (unit_int hf.density.integrable x) (fun v hv => indicator_of_mem hv _)
    (by linarith : 0 < 2+ν₀) hs h₄
  refine he.trans ?_
  change _ ≤ _ * Z
  rw [add_mul _ (2^j₀*J' + M) Z]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [add_mul _ M Z,mul_assoc ((2:ℝ)^j₀) J' Z]
  exact add_le_add le_rfl (le_mul_of_one_le_right hM.le hZ)

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
