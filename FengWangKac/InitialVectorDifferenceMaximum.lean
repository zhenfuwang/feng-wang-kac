import FengWangKac.InitialVectorDifferenceTest

/-! # Comparison on a cylinder of centers and increments -/

noncomputable section
open Real Set Metric Filter
open scoped ContDiff Topology

namespace FengWangKac.InitialVectorDifference
open InitialDifference

variable {ι : Type*} [Fintype ι] {g : ι → ℝ → Velocity → ℝ}
  {A B L D T ρ : ℝ} {y : Velocity}

private theorem continuous_test
    (hu : ∀ i, ContinuousOn (Function.uncurry (g i)) (Ici 0 ×ˢ univ))
    (A B L : ℝ) (y : Velocity) :
    ContinuousOn (fun z : ℝ × Velocity × Velocity =>
        test g A B L y z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ closedBall y ρ ×ˢ closedBall 0 ρ) := by
  let K := Icc (0:ℝ) T ×ˢ closedBall y ρ ×ˢ closedBall (0:Velocity) ρ
  have hh (i : ι) (f : ℝ × Velocity × Velocity → Velocity) (hf : Continuous f) :
      ContinuousOn (fun z => g i z.1 (f z)) K :=
    (hu i).comp (continuous_fst.prodMk hf).continuousOn fun _ hz => ⟨hz.1.1,mem_univ _⟩
  have hp : Continuous (fun z : ℝ × Velocity × Velocity =>
      quartic (A+L*z.1) B y z.2.1 z.2.2) := by unfold quartic; fun_prop
  refine ContinuousOn.sub ?_ hp.continuousOn
  unfold energy
  refine continuousOn_finset_sum _ fun i _ => ?_
  have h₁ := hh i (fun z => z.2.1+z.2.2) (by fun_prop)
  have h₂ := hh i (fun z => z.2.1-z.2.2) (by fun_prop)
  have h₃ := hh i (fun z => z.2.1) (by fun_prop)
  exact ((h₁.add h₂).sub (continuousOn_const.mul h₃)).pow 2

private theorem interior {t : ℝ} {x k : Velocity} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 0 < L) (hρ : 0 < ρ) (ht : t ∈ Icc 0 T) (hx' : ‖x-y‖ ≤ ρ) (hk₀ : ‖k‖ ≤ ρ)
    (hi : ∀ x h, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ → energy g 0 x h ≤ A * ‖h‖^4)
    (hb : ∀ t ∈ Ioc 0 T, ∀ x h, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ →
      energy g t x h ≤ B * ρ^2 * ‖h‖^4)
    (hpos : 0 < test g A B L y t x k) :
    k ≠ 0 ∧ t ∈ Ioc 0 T ∧ x ∈ ball y ρ ∧ k ∈ ball (0 : Velocity) ρ := by
  have hne : k ≠ 0 := by
    intro heq
    simp [heq,test,energy,diff,quartic,two_mul] at hpos
  have hgap : ‖k‖^4 * (A+L*t+B*(‖x-y‖^2+‖k‖^2)) < energy g t x k := sub_pos.mp hpos
  have ht₀ : 0 < t := by
    rcases ht.1.eq_or_lt with ht' | ht'
    · change 0 = t at ht'
      subst t
      have hi' := hgap.trans_le (hi x k hx' hk₀)
      rw [mul_zero,add_zero,mul_comm A] at hi'
      exact (hi'.not_ge (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (by positivity)) (pow_nonneg (norm_nonneg k) 4))).elim
    · exact ht'
  have ht' : t ∈ Ioc 0 T := ⟨ht₀,ht.2⟩
  have hr : ‖x-y‖^2 + ‖k‖^2 < ρ^2 := by
    by_contra! hp
    apply (hgap.trans_le (hb t ht' x k hx' hk₀)).not_ge
    rw [mul_comm (B * ρ^2)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hp hB).trans (le_add_of_nonneg_left (by positivity)))
      (pow_nonneg (norm_nonneg k) 4)
  have hxi : x ∈ ball y ρ := by
    rw [mem_ball,dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hρ.le).mp
      ((le_add_of_nonneg_right (sq_nonneg ‖k‖)).trans_lt hr)
  have hki : k ∈ ball (0:Velocity) ρ := by
    rw [mem_ball,dist_zero_right]
    exact (sq_lt_sq₀ (norm_nonneg _) hρ.le).mp
      ((le_add_of_nonneg_left (sq_nonneg ‖x-y‖)).trans_lt hr)
  exact ⟨hne,ht',hxi,hki⟩

theorem compare (hu : ∀ i, ContinuousOn (Function.uncurry (g i)) (Ici 0 ×ˢ univ))
    (hf : ∀ i t, 0 < t → ContDiff ℝ (1+1) (g i t))
    (hd : ∀ i t, 0 < t → ∀ x h, DifferentiableAt ℝ (fun s => diff (g i s) x h) t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 < L) (hT : 0 < T) (hLT : L*T ≤ 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hbig : D + 10*B*D + (12*(A+1)+50*B)*D < L)
    (hi : ∀ x h, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ → energy g 0 x h ≤ A * ‖h‖^4)
    (hb : ∀ t ∈ Ioc 0 T, ∀ x h, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ →
      energy g t x h ≤ B * ρ^2 * ‖h‖^4)
    (hc : ∀ t ∈ Ioc 0 T, ∀ x h, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ → ComparisonData g D t x h)
    (h : Velocity) (hh : ‖h‖ ≤ ρ) :
    energy g T y h ≤ ‖h‖^4 * (A + L*T + B * ‖h‖^2) := by
  by_contra! hfail
  have hz : 0 < test g A B L y T y h := by
    simpa [test,quartic] using sub_pos.mpr hfail
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := T)).prod
    ((isCompact_closedBall y ρ).prod (isCompact_closedBall (0:Velocity) ρ))
  have hu' := continuous_test (T := T) (ρ := ρ) hu A B L y
  have hmem : (T,y,h) ∈ Icc 0 T ×ˢ closedBall y ρ ×ˢ closedBall 0 ρ :=
    ⟨⟨hT.le,le_rfl⟩,mem_closedBall_self hρ.le,by simpa using hh⟩
  obtain ⟨⟨t,x,k⟩,⟨ht,hx,hk'⟩,hm⟩ := hk.exists_isMaxOn ⟨_,hmem⟩ hu'
  have hmax (s : ℝ) (w z : Velocity) (hs : s ∈ Icc 0 T)
      (hw : w ∈ closedBall y ρ) (hz : z ∈ closedBall (0:Velocity) ρ) :
      test g A B L y s w z ≤ test g A B L y t x k := by
    have hr := hm (show (s,w,z) ∈ Icc 0 T ×ˢ closedBall y ρ ×ˢ closedBall 0 ρ from
      ⟨hs,hw,hz⟩)
    dsimp only at hr
    exact hr
  have hpos : 0 < test g A B L y t x k :=
    hz.trans_le (hmax T y h hmem.1 hmem.2.1 hmem.2.2)
  have hx' : ‖x-y‖ ≤ ρ := by simpa [mem_closedBall,dist_eq_norm] using hx
  have hk₀ : ‖k‖ ≤ ρ := by simpa using hk'
  obtain ⟨hne,ht',hxi,hki⟩ := interior hA hB hL hρ ht hx' hk₀ hi hb hpos
  have ht₀ : 0 < t := ht'.1
  refine no_max (g := g) (t := t) (x := x) (h := k) (y := y)
    (fun i => hf i t ht₀) (fun i => hd i t ht₀ x k) hA hB hL ht₀
    ((mul_le_mul_of_nonneg_left ht.2 hL.le).trans hLT)
    (hx'.trans hρ') (hk₀.trans hρ') hne (hc t ht' x k hx' hk₀) hbig ?_ ?_
  · exact fun s hs => hmax s x k ⟨hs.1,hs.2.trans ht.2⟩ hx hk'
  · intro p q
    have hp : Continuous (fun r : ℝ => x + r • p) := by fun_prop
    have hq : Continuous (fun r : ℝ => k + r • q) := by fun_prop
    have hp' := hp.continuousAt (x := 0) (isOpen_ball.mem_nhds
      (show x + (0:ℝ) • p ∈ ball y ρ by simpa using hxi))
    have hq' := hq.continuousAt (x := 0) (isOpen_ball.mem_nhds
      (show k + (0:ℝ) • q ∈ ball 0 ρ by simpa using hki))
    filter_upwards [hp',hq'] with r hrp hrq
    simpa only [zero_smul,add_zero] using hmax t (x+r • p) (k+r • q) ht
      (ball_subset_closedBall hrp) (ball_subset_closedBall hrq)

end FengWangKac.InitialVectorDifference
