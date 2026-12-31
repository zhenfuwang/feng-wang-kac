import FengWangKac.BoltzmannHSUwTaylor

/-! # Separating leading and lower-order moments in the independent-sum estimate -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology
namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Sharp Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r n : ℕ} {f g : α → ℝ}
  {w v z a b c d s t B C D K R M : ℝ}
def leading (r : ℕ) := (exp 8 * (r:ℝ))^r
def lower (r : ℕ) := exp (4*r) * defect r

theorem leading_nn (r : ℕ) : 0 ≤ leading r := by unfold leading; positivity
theorem lower_pos (r : ℕ) : 0 < lower r := mul_pos (exp_pos _) (defect_pos _)

theorem coefficient_le (r : ℕ) :
    exp (4*r) * (4*r) * (r:ℝ)^r ≤ leading r := by
  rw [leading,mul_pow,← exp_nat_mul,show (r:ℝ)*8 = 4*r+4*r by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
    (exp_pos _).le) (by positivity)

theorem price_le (hr : 0 < r) (hm : 0 < m) (hb : 0 ≤ B) :
    (m:ℝ) * exp (4*r) * (4*r * (((r:ℝ)*m*B)^r)/m + defect r * D) ≤
      leading r * ((m:ℝ)*B)^r + lower r * m * D := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq (by unfold lower; ring))
  rw [mul_div_assoc',mul_assoc (r:ℝ) _ B,mul_pow,← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (coefficient_le r)
    (show 0 ≤ ((m:ℝ)*B)^r by positivity))
  field_simp

theorem improved_absorb (hr : 0 < r) (hm : 0 < m) (hw : 0 ≤ w) (hb : 0 ≤ B) :
    w^r + 4*(r:ℝ)^2*(w^(r-1)*B) + defect r * D ≤
      (1 + 4*(r:ℝ)/m)*w^r + (4*r * (((r:ℝ)*m*B)^r)/m + defect r * D) := by
  have hh := absorb hr hw hb (Nat.mul_pos hr hm)
  rw [Nat.cast_mul,le_div_iff₀ (by positivity : 0 < (r:ℝ)*m)] at hh
  rw [mul_right_comm (r:ℝ) _ B] at hh
  have hm' : (0:ℝ) < m := by positivity
  apply le_of_mul_le_mul_right _ hm'
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r : 0 ≤ (r:ℝ))]

theorem recurse (hr : 0 < r) (hm : 0 < m) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (W : Finset (Fin m) → (Fin m → α) → ℝ)
    (hw : ∀ s, Test (W s)) (hp : ∀ s X, 0 ≤ W s X) (h₀ : ∀ X, W ∅ X = 0)
    (h : ∀ s, ∀ i ∉ s, ∀ X, (∫ y, W (insert i s) (Function.update X i y)^r ∂μ) ≤
      W s X ^ r + 4*(r:ℝ)^2 * (W s X ^ (r-1) * B) + defect r * D)
    (s : Finset (Fin m)) :
    (∫ X, W s X ^ r ∂law μ m) ≤ leading r * ((m:ℝ)*B)^r + lower r * m * D := by
  let A := 4*r * (((r:ℝ)*m*B)^r)/m + defect r * D
  let Y := fun t => ∫ X, W t X ^ r ∂law μ m
  have hy : Y ∅ = 0 := by simp [Y,h₀,zero_pow hr.ne']
  have ha : 0 ≤ A := by have := defect_pos r; unfold A; positivity
  refine le_trans (iteration hm (show 0 ≤ (4:ℝ)*r by positivity) ha Y hy ?_ s)
    (price_le hr hm hb)
  intro t i hi
  have h₁ := (hw (insert i t)).pow r
  have h₂ := (hw t).pow r
  have h₃ := ((h₁.comp (show Measurable (fun z : (Fin m → α) × α =>
    Function.update z.1 i z.2) from measurable_update')).int μ).integ (law μ m)
  unfold Y
  rw [integral_refresh i (h₁.integ _) h₁.meas]
  refine le_trans (integral_mono h₃
    ((((h₂.integ _).const_mul (1+4*r/m))).add'' (integrable_const A)) ?_) ?_
  · exact fun X => (h t i hi X).trans (improved_absorb hr hm (hp t X) hb)
  rw [integral_add ((h₂.integ _).const_mul _) (integrable_const A),integral_const_mul]
  simp

end FengWangKac.Boltzmann.Continuation.Fluctuation
