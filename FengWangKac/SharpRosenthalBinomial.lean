import FengWangKac.SharpRosenthalRecursion

/-!
# Binomial counts of exceptional rows
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {m r : ℕ} {μ : Measure α} [IsProbabilityMeasure μ]

def statistic (f : α → ℝ) (s : Finset (Fin m)) (X : Fin m → α) := ∑ i ∈ s, f (X i)

theorem statistic_test {f : α → ℝ} (hf : Test f) (s : Finset (Fin m)) :
    Test (statistic f s) :=
  Test.sum s (u := fun i (X : Fin m → α) => f (X i)) fun i => hf.comp (measurable_pi_apply i)

omit [MeasurableSpace α] in
theorem statistic_insert (f : α → ℝ) {s : Finset (Fin m)} {i : Fin m} (hi : i ∉ s)
    (X : Fin m → α) (y : α) :
    statistic f (insert i s) (Function.update X i y) = statistic f s X + f y := by
  rw [statistic,sum_insert hi,Function.update_self,add_comm]
  refine congrArg (· + f y) (sum_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

def countTest (U : Set α) (X : Fin m → α) :=
  ∑ i, U.indicator (fun _ => (1:ℝ)) (X i)

def momentScale (r : ℕ) := exp (jump r) * jump r

theorem momentScale_pos (r : ℕ) : 0 < momentScale r := mul_pos (exp_pos _) (jump_pos _)

theorem binomial_moment (hm : 0 < m) (hr : 0 < r) {U : Set α} (hu : MeasurableSet U) :
    let z := m * μ.real U
    (∫ X, |countTest U X| ^ r ∂law μ m) ≤ momentScale r * (z ^ r + z) := by
  let f := U.indicator (fun _ => (1:ℝ))
  have hf : Test f := by
    refine ⟨measurable_const.indicator hu,1,fun x => ?_⟩
    by_cases h : x ∈ U <;> simp [f,h]
  have hp (x) : 0 ≤ f x := by by_cases h : x ∈ U <;> simp [f,h]
  have hpow (x) : f x ^ r = f x := by
    by_cases h : x ∈ U <;> simp [f,h,zero_pow hr.ne']
  have he : (∫ x, f x ∂μ) = μ.real U := by
    unfold f
    rw [integral_indicator hu]
    simp
  have hn (s : Finset (Fin m)) (X : Fin m → α) : 0 ≤ statistic f s X :=
    sum_nonneg fun _ _ => hp _
  have hs : ∀ X : Fin m → α, |countTest U X| = statistic f univ X :=
    fun X => abs_of_nonneg (hn _ X)
  dsimp only
  simp_rw [hs]
  refine recursion hr hm (jump_pos r).le measureReal_nonneg measureReal_nonneg
    (statistic f) (statistic_test hf) hn (by simp [statistic]) ?_ _
  intro s i hi X
  simp_rw [statistic_insert f hi]
  let w := statistic f s X
  let b := jump r * (w^(r-1) + 1)
  have h₁ : Integrable (fun y => (w + f y)^r) μ :=
    (((Test.const w).add hf).pow r).integ μ
  have h₂ := (integrable_const (w^r)).add'' ((hf.integ μ).const_mul b)
  refine (integral_mono h₁ h₂ (fun y => ?_)).trans_eq ?_
  · have ht := taylor hr (hn s X) (hp y) (z := 0) (by simpa using mul_nonneg (hn s X) (hp y))
    rw [hpow,mul_zero,add_zero,mul_zero,add_zero] at ht
    refine ht.trans_eq ?_
    unfold b w
    ring
  rw [integral_add (integrable_const _) ((hf.integ μ).const_mul b),integral_const_mul,he]
  simp [b,w]
  ring

theorem root_bound {A X Y Z : ℝ} (hr : 0 < r)
    (ha : 0 ≤ A) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (h : A ≤ X * (Y ^ r + Z ^ r)) :
    A ^ (r : ℝ)⁻¹ ≤ X ^ (r : ℝ)⁻¹ * (Y + Z) := by
  have he := h.trans (mul_le_mul_of_nonneg_left (pow_add_pow_le hy hz hr.ne') hx)
  refine (rpow_le_rpow ha he (by positivity : 0 ≤ (r:ℝ)⁻¹)).trans_eq ?_
  rw [Real.mul_rpow hx (by positivity),pow_rpow_inv_natCast (by positivity) hr.ne']

theorem binomial (hm : 0 < m) (hr : 0 < r) {U : Set α} (hu : MeasurableSet U) :
    let z := m * μ.real U
    (∫ X, |countTest U X| ^ r ∂law μ m) ^ (r:ℝ)⁻¹ ≤
      momentScale r ^ (r:ℝ)⁻¹ * (z + z ^ (r:ℝ)⁻¹) := by
  intro z
  have hz : 0 ≤ z := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  refine root_bound hr (integral_nonneg fun _ => by positivity)
    (momentScale_pos r).le hz (by positivity) ?_
  rw [← Real.rpow_natCast (z ^ (r:ℝ)⁻¹),Real.rpow_inv_rpow hz (by positivity : (r:ℝ) ≠ 0)]
  exact binomial_moment hm hr hu

end FengWangKac.Sharp.Rosenthal
