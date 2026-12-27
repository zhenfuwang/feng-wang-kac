import FengWangKac.InitialBernstein

/-!
# Common Gaussian envelopes close to the initial time

The length of the short interval can depend on the solution. Both
Gaussian constants are chosen before the solution.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}
variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
open MomentGrowth

theorem uniform_gaussian_control (a : InitialBounds) :
    ∃ l > (0:ℝ), ∃ L > (0:ℝ), ∀ u σ, InitialControl a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∃ τ > (0:ℝ), ∀ t, 0 ≤ t → t ≤ τ → GaussianProfile l L (u t) := by
  let d := exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁)
  let b := 2 * a.L₁
  let l := min (2*a.L₀)⁻¹ (d * exp (-1))
  let L := max (exp 1 * a.L₀) b
  have hd : 0 < d := exp_pos _
  have hb : 0 < b := mul_pos zero_lt_two a.gradient_pos
  have hL := a.gaussian_pos
  refine ⟨l,by unfold l; positivity,L,hb.trans_le (le_max_right _ _),?_⟩
  intro u σ hi h hs hn
  have hm := h.mass_of_upper_control hi hs (h.local_upper_of_control hi hn)
  obtain ⟨K,hK,C,hC,_,_,hk,hc⟩ := h.coefficients_of_local_norms hi hs hn 1 zero_le_one
  have hq (t) (ht : 0 < t) (ht' : t ≤ 1) := (hc t ⟨ht,ht'⟩).upper
  have hf (t) (ht : 0 < t) (ht' : t ≤ 1) (v p : Velocity) :
      frameQuadratic (σ t v) p ≤ C * ‖p‖ ^ 2 := by
    rw [h.factor t ht]
    exact hq t ht ht' v p
  let κ := 2 * b * (3 * C) + 1
  have hκ : 0 < κ := by unfold κ; positivity
  have hd' : 0 < decay K C := by unfold decay; positivity
  let τ := min 1 (min (1 / κ) (min (1 / decay K C) (a.L₀ / (4*C))))
  refine ⟨τ,by unfold τ; positivity,?_⟩
  intro t ht ht'
  obtain ⟨ht₁,hκ',hd'',htL⟩ := (le_min_iff.mp ht').imp_right
    (fun h => (le_min_iff.mp h).imp_right le_min_iff.mp)
  have hκt : κ * t ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hκ).mp hκ'
  have hdt : decay K C * t ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hd').mp hd''
  have hβ : l ≤ beta a.L₀ C t := by
    refine (min_le_left _ _).trans (inv_anti₀ (by positivity) ?_)
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*C)).mp htL]
  have hh (v) : gaussianBarrier d b κ t v ≤ u t v :=
    h.finite_lower_control hi hC hq t ht ht₁ v
  have hp (v) := (gaussianBarrier_pos hd b κ t v).trans_le (hh v)
  refine ⟨⟨hp,hm t ht⟩,ae_of_all _ (fun v => ?_),ae_of_all _ (fun v => ?_)⟩
  · refine le_trans ?_ (hh v)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le).trans ?_
    rw [gaussianBarrier,mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd.le
    have hLb : b ≤ L := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right hLb (sq_nonneg ‖v‖),hκt]
  · have he := widening_bound_until h hK hL hC (fun s ht ht' => hk s ⟨ht,ht'⟩)
      hi.gaussian hf t ht ht₁ v
    rw [← mul_assoc] at he
    refine he.trans (mul_le_mul ?_ ?_ (exp_pos _).le (hb.trans_le (le_max_right _ _)).le)
    · exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hdt) hL.le).trans (le_max_left _ _)
    · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (sq_nonneg _))

end FengWangKac.Sharp
