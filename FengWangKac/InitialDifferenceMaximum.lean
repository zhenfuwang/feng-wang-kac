import FengWangKac.InitialDifferenceTest

/-! # The maximum principle for symmetric spatial increments -/

noncomputable section
open Real Set Metric Filter
open scoped ContDiff Topology

namespace FengWangKac.InitialDifference

variable {u : ℝ → Velocity → ℝ} {A B L e D T ρ : ℝ} {y : Velocity}

private theorem continuous_test
    (hu : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (A B L e : ℝ) (y : Velocity) :
    ContinuousOn (fun z : ℝ × Velocity × Velocity =>
        test u A B L e y z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ closedBall y ρ ×ˢ closedBall 0 ρ) := by
  let K := Icc (0:ℝ) T ×ˢ closedBall y ρ ×ˢ closedBall (0:Velocity) ρ
  have hh (f : ℝ × Velocity × Velocity → Velocity) (hf : Continuous f) :
      ContinuousOn (fun z => u z.1 (f z)) K :=
    hu.comp (continuous_fst.prodMk hf).continuousOn fun _ hz => ⟨hz.1.1,mem_univ _⟩
  have h₁ := hh (fun z => z.2.1+z.2.2) (by fun_prop)
  have h₂ := hh (fun z => z.2.1-z.2.2) (by fun_prop)
  have h₃ := hh (fun z => z.2.1) (by fun_prop)
  have hp : Continuous (fun z : ℝ × Velocity × Velocity =>
      penalty (A+L*z.1) B y z.2.1 z.2.2) := by unfold penalty; fun_prop
  exact (continuousOn_const.mul ((h₁.add h₂).sub (continuousOn_const.mul h₃))).sub hp.continuousOn

theorem compare_sign (hu : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hf : ∀ t, 0 < t → ContDiff ℝ (1+1) (u t))
    (hd : ∀ t, 0 < t → ∀ x h, DifferentiableAt ℝ (fun s => diff (u s) x h) t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 < L) (hT : 0 < T) (hLT : L*T ≤ 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : |e| = 1)
    (hbig : D + 6*B*D + (2*(A+1)+18*B)*D < L)
    (hi : ∀ x h, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ → |diff (u 0) x h| ≤ A * ‖h‖^2)
    (hb : ∀ t ∈ Ioc 0 T, ∀ x h, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ →
      |diff (u t) x h| ≤ B * ρ^2 * ‖h‖^2)
    (hc : ∀ t ∈ Ioc 0 T, ∀ x h, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ → ComparisonData u D t x h)
    (h : Velocity) (hh : ‖h‖ ≤ ρ) :
    e * diff (u T) y h ≤ ‖h‖^2 * (A + L*T + B * ‖h‖^2) := by
  by_contra! hfail
  have hz : 0 < test u A B L e y T y h := by
    simpa [test,penalty] using sub_pos.mpr hfail
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := T)).prod
    ((isCompact_closedBall y ρ).prod (isCompact_closedBall (0:Velocity) ρ))
  have hu' := continuous_test (T := T) (ρ := ρ) hu A B L e y
  have hmem : (T,y,h) ∈ Icc 0 T ×ˢ closedBall y ρ ×ˢ closedBall 0 ρ :=
    ⟨⟨hT.le,le_rfl⟩,mem_closedBall_self hρ.le,by simpa using hh⟩
  obtain ⟨⟨t,x,k⟩,⟨ht,hx,hk'⟩,hm⟩ := hk.exists_isMaxOn ⟨_,hmem⟩ hu'
  have hpos : 0 < test u A B L e y t x k := hz.trans_le (hm hmem)
  have hx' : ‖x-y‖ ≤ ρ := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hk₀ : ‖k‖ ≤ ρ := by simpa using hk'
  have hne : k ≠ 0 := by
    intro heq
    simp [heq,test,diff,penalty,two_mul] at hpos
  have hgap : ‖k‖^2 * (A+L*t+B*(‖x-y‖^2+‖k‖^2)) < |diff (u t) x k| :=
    (sub_pos.mp hpos).trans_le ((le_abs_self _).trans_eq (by rw [abs_mul,he,one_mul]))
  have ht₀ : 0 < t := by
    rcases ht.1.eq_or_lt with ht' | ht'
    · change 0 = t at ht'
      subst t
      have hi' := hgap.trans_le (hi x k hx' hk₀)
      rw [mul_zero,add_zero,mul_comm A] at hi'
      exact (hi'.not_ge (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (by positivity)) (sq_nonneg _))).elim
    · exact ht'
  have ht' : t ∈ Ioc 0 T := ⟨ht₀,ht.2⟩
  have hr : ‖x-y‖^2 + ‖k‖^2 < ρ^2 := by
    by_contra! hp
    apply (hgap.trans_le (hb t ht' x k hx' hk₀)).not_ge
    rw [mul_comm (B * ρ^2)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hp hB).trans (le_add_of_nonneg_left (by positivity)))
      (sq_nonneg _)
  have hxi : x ∈ ball y ρ := by
    rw [mem_ball,dist_eq_norm]
    nlinarith only [hr,hρ,sq_nonneg ‖k‖,norm_nonneg (x-y)]
  have hki : k ∈ ball (0:Velocity) ρ := by
    rw [mem_ball,dist_zero_right]
    nlinarith only [hr,hρ,sq_nonneg ‖x-y‖,norm_nonneg k]
  refine test_no_max (hf t ht₀) (hd t ht₀ x k) hA hB ht₀
    ((mul_le_mul_of_nonneg_left ht.2 hL.le).trans hLT) he
    (hx'.trans hρ') (hk₀.trans hρ') hne (hc t ht' x k hx' hk₀) hbig ?_ ?_
  · exact fun s hs => hm (show (s,x,k) ∈ _ from ⟨⟨hs.1,hs.2.trans ht.2⟩,hx,hk'⟩)
  · intro p q
    have hp : Continuous (fun r : ℝ => x + r • p) := by fun_prop
    have hq : Continuous (fun r : ℝ => k + r • q) := by fun_prop
    have hp' := hp.continuousAt (x := 0) (isOpen_ball.mem_nhds
      (show x + (0:ℝ) • p ∈ ball y ρ by simpa using hxi))
    have hq' := hq.continuousAt (x := 0) (isOpen_ball.mem_nhds
      (show k + (0:ℝ) • q ∈ ball 0 ρ by simpa using hki))
    filter_upwards [hp',hq'] with r hrp hrq
    simpa using hm (show (t,x+r • p,k+r • q) ∈ _ from
      ⟨ht,ball_subset_closedBall hrp,ball_subset_closedBall hrq⟩)

end FengWangKac.InitialDifference
