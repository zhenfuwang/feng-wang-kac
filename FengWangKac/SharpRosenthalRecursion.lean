import FengWangKac.SharpRosenthalTaylor
import FengWangKac.SharpRosenthalTest

/-!
# A finite recursion for adding independent coordinates
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {r m : ℕ} {w B C D : ℝ}

theorem absorb (hr : 0 < r) (hw : 0 ≤ w) (hb : 0 ≤ B) (hm : 0 < m) :
    w^(r-1)*B ≤ (w^r + ((m:ℝ)*B)^r)/m := by
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)),mul_assoc,mul_comm B]
  have h (x : ℝ) : x^(r-1) * x = x^r := by
    rw [← pow_succ,Nat.sub_add_cancel hr]
  rcases le_total w ((m:ℝ)*B) with h₁|h₁
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw h₁ _) (by positivity)).trans_eq (h _)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (h _)

theorem iteration (hm : 0 < m) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (X : Finset (Fin m) → ℝ) (h₀ : X ∅ = 0)
    (h : ∀ s, ∀ i ∉ s, X (insert i s) ≤ (1 + C/m) * X s + D)
    (s : Finset (Fin m)) :
    X s ≤ (m:ℝ) * exp C * D := by
  let b := 1 + C/m
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb' := zero_le_one.trans hb
  have h₁ (t : Finset (Fin m)) : X t ≤ t.card * b^t.card * D := by
    induction t using Finset.induction_on with
    | empty => simp [h₀]
    | @insert i t hi ih =>
      refine (h t i hi).trans ?_
      rw [card_insert_of_notMem hi,Nat.cast_succ]
      have hD := le_mul_of_one_le_left hd (one_le_pow₀ hb (n := t.card+1))
      refine (add_le_add (mul_le_mul_of_nonneg_left ih hb') hD).trans_eq ?_
      rw [pow_succ]
      ring
  have h₂ : s.card ≤ m := by simpa using card_le_univ s
  have h₃ : b ^ s.card ≤ exp C := by
    refine (pow_le_pow_right₀ hb h₂).trans ?_
    have h₄ : b ≤ exp (C/m) := (add_comm _ _).trans_le (add_one_le_exp _)
    refine (pow_le_pow_left₀ hb' h₄ m).trans_eq ?_
    rw [← exp_nat_mul,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  exact (h₁ s).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr h₂) h₃ (by positivity) (by positivity)) hd)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem recursion (hr : 0 < r) (hm : 0 < m) (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (W : Finset (Fin m) → (Fin m → α) → ℝ)
    (hw : ∀ s, Test (W s)) (hp : ∀ s X, 0 ≤ W s X) (h₀ : ∀ X, W ∅ X = 0)
    (h : ∀ s, ∀ i ∉ s, ∀ X, (∫ y, W (insert i s) (Function.update X i y)^r ∂μ) ≤
      W s X ^ r + C * (W s X ^ (r-1) * B + D))
    (s : Finset (Fin m)) :
    (∫ X, W s X ^ r ∂law μ m) ≤ exp C * C * (((m:ℝ)*B)^r + m*D) := by
  let A := C * (((m:ℝ)*B)^r / m + D)
  let Y := fun t => ∫ X, W t X ^ r ∂law μ m
  have hy : Y ∅ = 0 := by simp [Y,h₀,zero_pow hr.ne']
  have ha : 0 ≤ A := by unfold A; positivity
  refine le_trans (iteration hm hc ha Y hy ?_ s) (le_of_eq ?_)
  · intro t i hi
    have h₁ := (hw (insert i t)).pow r
    have h₂ := (hw t).pow r
    have h₃ := ((h₁.comp (show Measurable (fun z : (Fin m → α) × α =>
      Function.update z.1 i z.2) from measurable_update')).int μ).integ (law μ m)
    unfold Y
    rw [integral_refresh i (h₁.integ _) h₁.meas]
    refine le_trans (integral_mono h₃
      ((((h₂.integ _).const_mul (1+C/m))).add'' (integrable_const A)) ?_) ?_
    · intro X
      refine (h t i hi X).trans ?_
      have h₄ := mul_le_mul_of_nonneg_left (absorb hr (hp t X) hb hm) hc
      unfold A
      dsimp only
      simp only [div_eq_mul_inv] at h₄ ⊢
      linarith only [h₄]
    rw [integral_add ((h₂.integ _).const_mul _) (integrable_const A),integral_const_mul]
    simp
  · unfold A
    field_simp

end FengWangKac.Sharp.Rosenthal
