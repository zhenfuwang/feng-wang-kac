import FengWangKac.OrderedScale
import FengWangKac.InitialCouplingTaylor

/-!
# Local bounds for lower ordered derivatives

Iterate the ordinary mean value theorem on unit coordinate segments.
Somewhere in a ball of radius k the mixed partial of order k is bounded
by the sup norm of the function times 2^k. A bound at order k+1 then
controls that partial at the center. No continuity of the top derivative
is needed, including on the initial slice.
-/

noncomputable section
open Real Set Metric
open scoped ContDiff

namespace FengWangKac.Ordered
open Higher Bernstein HigherBernstein

variable {m : ℕ} {u : ℝ → Velocity → ℝ} {f : Velocity → ℝ}

private theorem Jets.difference (hf : Jets m f) (w : Velocity)
    (I : Word) (hi : I.length ≤ m) :
    partialD I (fun v => f (v+w) - f v) =
      fun v => partialD I f (v+w) - partialD I f v := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have hd := hf I hi
    have hs : Differentiable ℝ (fun v => partialD I f (v+w)) :=
      hd.comp (differentiable_id.add (differentiable_const _))
    rw [cons,ih (by simp at hi; omega),cons]
    funext x
    simp only [D,fderiv_fun_sub (hs x) (hd x),fderiv_comp_add_right,
      ContinuousLinearMap.sub_apply]

private theorem Jets.difference_jets (hf : Jets m f) (w : Velocity) :
    Jets m (fun v => f (v+w) - f v) := by
  intro I hi
  rw [hf.difference w I hi.le]
  exact ((hf I hi).comp (differentiable_id.add (differentiable_const _))).sub (hf I hi)

theorem Jets.small_partial (hf : Jets m f) (I : Word) (hi : I.length ≤ m)
    (v : Velocity) {K : ℝ} (hb : ∀ y, ‖y-v‖ ≤ I.length → |f y| ≤ K) :
    ∃ y, ‖y-v‖ ≤ I.length ∧ |partialD I f y| ≤ 2 ^ I.length * K := by
  induction I generalizing f K with
  | nil => exact ⟨v,by simp,by simpa using hb v (by simp)⟩
  | cons i I ih =>
    have hb' (y : Velocity) (hy : ‖y-v‖ ≤ I.length) :
        |f (y + basis i) - f y| ≤ 2*K := by
      have hy' : ‖y+basis i-v‖ ≤ (I.length : ℝ) + 1 := by
        rw [add_sub_right_comm]
        exact (norm_add_le _ _).trans (add_le_add hy (norm_basis _).le)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hb
      exact (abs_sub _ _).trans ((add_le_add (hb _ hy') (hb _ (by linarith))).trans_eq
        (two_mul K).symm)
    have hI : I.length < m := hi
    obtain ⟨y,hy,hb''⟩ := ih (hf.difference_jets (basis i)) hI.le hb'
    obtain ⟨t,ht,he⟩ := InitialCoupling.mean (hf I hI) y (basis i)
    refine ⟨y+t • basis i,?_,?_⟩
    · rw [add_sub_right_comm,List.length_cons,Nat.cast_add,Nat.cast_one]
      refine (norm_add_le _ _).trans (add_le_add hy ?_)
      rw [norm_smul,Real.norm_of_nonneg ht.1.le,norm_basis,mul_one]
      exact ht.2.le
    simp only [hf.difference _ I hI.le,he] at hb''
    rw [cons,List.length_cons,pow_succ,mul_assoc]
    exact hb''

/-- Uniform local bound on an entire tensor during a short closed time interval. -/
def BoundedOrder (m : ℕ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ R : ℝ, ∃ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ t ∈ Icc 0 δ,
    ∀ I : Word, I.length = m → ∀ v, ‖v‖ ≤ R → |partialD I (u t) v| ≤ C

theorem BoundedOrder.pred (hb : BoundedOrder (m+1) u)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hj : ∀ t, 0 ≤ t → Jets (m+1) (u t)) : BoundedOrder m u := by
  intro R
  obtain ⟨δ,hδ,C,hC,h⟩ := hb (R + m)
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := δ)).prod
    (isCompact_closedBall (0 : Velocity) (R+m))).exists_bound_of_continuousOn
      (hc.mono fun _ hz => ⟨hz.1.1,mem_univ _⟩)
  refine ⟨δ,hδ,3*C*m + 2^m * |M|,by positivity,?_⟩
  intro t ht I hi v hv
  have bound (y : Velocity) (hy : ‖y-v‖ ≤ I.length) : |u t y| ≤ |M| := by
    have he : ‖y‖ ≤ R+m := by
      rw [hi] at hy
      exact (norm_le_norm_sub_add y v).trans ((add_le_add hy hv).trans_eq (add_comm _ _))
    have hy' : y ∈ closedBall (0 : Velocity) (R+m) := by
      simpa only [mem_closedBall,dist_zero_right] using he
    exact (Real.norm_eq_abs _).symm.le.trans ((hM (t,y) ⟨ht,hy'⟩).trans (le_abs_self M))
  obtain ⟨y,hy,hs⟩ := (hj t ht.1).small_partial I (by omega) v bound
  rw [hi] at hy hs
  obtain ⟨s,hs',he⟩ := InitialCoupling.mean (hj t ht.1 I (by omega)) v (y-v)
  rw [add_sub_cancel] at he
  have hd : ‖s • (y-v)‖ ≤ m := by
    rw [norm_smul,Real.norm_of_nonneg hs'.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs'.2.le).trans hy
  have hl (i : Fin 3) :
      |D (basis i) (partialD I (u t)) (v + s • (y-v))| ≤ C :=
    h t ht (i::I) (by simp [hi]) _ ((norm_add_le _ _).trans (add_le_add hv hd))
  have hh : |partialD I (u t) y - partialD I (u t) v| ≤ 3*C*m := by
    rw [he]
    exact (InitialCoupling.apply_le _ hl _).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [abs_sub_comm] at hh
  simpa only [sub_add_cancel] using
    (abs_add_le _ _).trans (add_le_add hh hs)

theorem BoundedOrder.mono {k : ℕ} (hb : BoundedOrder m u)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hj : ∀ t, 0 ≤ t → Jets m (u t)) (hk : k ≤ m) : BoundedOrder k u := by
  induction m,hk using Nat.le_induction with
  | base => exact hb
  | succ j _ ih =>
    exact ih (hb.pred hc hj) (fun t ht => (hj t ht).mono (Nat.le_succ _))

end FengWangKac.Ordered
