import FengWangKac.SharpRosenthalHilbert

/-!
# Decoupling and estimating one split sum
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r : ℕ}

def splitSum (H : α × α → ℝ) (s : Finset (Fin m)) (X : Fin m → α) :=
  ∑ i ∈ s, ∑ j ∈ sᶜ, H (X i,X j)

theorem split_test (h : Test H) (s : Finset (Fin m)) : Test (splitSum H s) :=
  Test.sum s (u := fun i (X : Fin m → α) => ∑ j ∈ sᶜ, H (X i,X j))
    fun i => Test.sum _ (u := fun j (X : Fin m → α) => H (X i,X j))
      fun j => h.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

omit [MeasurableSpace α] in
theorem split_mix (H : α × α → ℝ) (s : Finset (Fin m)) (X Y : Fin m → α) :
    splitSum H s (mix s X Y) = statistic (path H sᶜ X) s Y := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [mix,if_pos hi,if_neg (mem_compl.mp hj)]

theorem split_bound (hm : 0 < m) (hr : 0 < r) (h : Test H)
    (hs : ∀ x y, H (x,y) = H (y,x)) (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0)
    (s : Finset (Fin m)) :
    (∫ X, (splitSum H s X ^ 2)^r ∂law μ m) ≤
      momentScale r * ((m:ℝ)^r * (∫ X, square μ H sᶜ X ^ r ∂law μ m) +
        m * ∫ X, ∫ x, (path H sᶜ X x ^ 2)^r ∂μ ∂law μ m) := by
  have hi := (((split_test h s).pow 2).pow r).integ (law μ m)
  have h₁ := ((square_test h μ sᶜ).pow r).integ (law μ m)
  have h₂ := ((((path_joint h sᶜ).pow 2).pow r).int μ).integ (law μ m)
  rw [integral_mix s hi]
  refine le_trans (integral_mono ((mix_law s).integrable_comp_of_integrable hi).integral_prod_left
    (((h₁.const_mul ((m:ℝ)^r)).add'' (h₂.const_mul m)).const_mul (momentScale r)) ?_) ?_
  · intro X
    simp only [split_mix]
    have h₃ := scalar hm hr (path_test h sᶜ X) (path_zero h hs h₀ sᶜ X) s
    rw [mul_pow] at h₃
    exact h₃
  rw [integral_const_mul,integral_add (h₁.const_mul _) (h₂.const_mul _),
    integral_const_mul,integral_const_mul]

end FengWangKac.Sharp.Rosenthal
