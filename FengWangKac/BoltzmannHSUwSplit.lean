import FengWangKac.BoltzmannHSUwSections

/-! # A refined estimate for the decoupled pair sum -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology
namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Sharp Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r n : ℕ} {f g : α → ℝ}
  {w v z a b c d s t B C D K R M : ℝ}
theorem refined_split (hm : 0 < m) (hr : 0 < r) (h : Test H)
    (hs : ∀ x y, H (x,y) = H (y,x)) (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0)
    (s : Finset (Fin m)) :
    (∫ X, (splitSum H s X ^ 2)^r ∂law μ m) ≤
      (leading r * (m:ℝ)^r) * (∫ X, square μ H sᶜ X ^ r ∂law μ m) +
        (lower r * m) * ∫ X, ∫ x, (path H sᶜ X x ^ 2)^r ∂μ ∂law μ m := by
  have hi := (((split_test h s).pow 2).pow r).integ (law μ m)
  have h₁ := ((square_test h μ sᶜ).pow r).integ (law μ m)
  have h₂ := ((((path_joint h sᶜ).pow 2).pow r).int μ).integ (law μ m)
  rw [integral_mix s hi]
  refine le_trans (integral_mono ((mix_law s).integrable_comp_of_integrable hi).integral_prod_left
    ((h₁.const_mul (leading r * (m:ℝ)^r)).add'' (h₂.const_mul (lower r * m))) ?_) ?_
  · intro X
    simp only [split_mix]
    have h₃ := sum_moment hm hr (path_test h sᶜ X) (path_zero h hs h₀ sᶜ X) s
    rw [mul_pow,← mul_assoc] at h₃
    exact h₃
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),
    integral_const_mul,integral_const_mul]

def rawBound (r : ℕ) (n A B D : ℝ) :=
  4^(2*r) * ((leading r * n^r) * (leading r * (n*A)^r + lower r*n*B) +
    (lower r*n) * (momentScale r * (n^r * B + n*D)))

def rowMoment (μ : Measure α) (H : α × α → ℝ) (r : ℕ) :=
  ∫ x, rowVariance μ H x ^ r ∂μ

def fullMoment (μ : Measure α) (H : α × α → ℝ) (r : ℕ) :=
  ∫ x, ∫ y, (H (x,y)^2)^r ∂μ ∂μ

theorem raw (hm : 0 < m) (hr : 0 < r) (h : Test H)
    (hs : ∀ x y, H (x,y) = H (y,x)) (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0) :
    (∫ X, |offDiagonal H X| ^ (2*r) ∂law μ m) ≤
      rawBound r m (variance μ H) (rowMoment μ H r) (fullMoment μ H r) := by
  apply decouple h
  intro s
  have hl := leading_nn r
  have hd := lower_pos r
  exact (refined_split hm hr h hs h₀ s).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hilbert_moment hm hr h hs h₀ sᶜ) (by positivity))
      (mul_le_mul_of_nonneg_left (scalar_sections hm hr h h₀ sᶜ) (by positivity)))

end FengWangKac.Boltzmann.Continuation.Fluctuation
