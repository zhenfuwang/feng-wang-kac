import FengWangKac.OrderedInitialEvolution
import FengWangKac.OrderedInitialComparison

/-! # Initial affine and gradient errors for the differentiated equation -/

noncomputable section
open Set Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.OrderedInitial.Data
open Higher Bernstein HigherBernstein InitialBernstein

variable {k : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {K c t R : ℝ} (d : Data k u σ K c)
include d

theorem initial_diff (I : Index k) : Differentiable ℝ (component u I 0) :=
  d.jets (List.ofFn I) (by simp)

theorem initial_slope (I : Index k) (i : Fin 3) :
    Differentiable ℝ (D (basis i) (component u I 0)) :=
  d.jets (i::List.ofFn I) (by simp)

theorem affine :
    ∃ J ≥ (1:ℝ), ∃ L : ℝ, 14*K+1 ≤ L ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ y v, ∀ I : Index k,
        |residual (component u I) y t v| ≤ J*(‖v-y‖^2+L*t) := by
  have hK := d.Kpos
  let E := cost k K
  let J := 1 + 9*K
  let L := 14*K+1 + E
  have hE : 0 < E := cost_pos _ hK
  have hJ : 1 ≤ J := le_add_of_nonneg_right (by positivity)
  have hL : 14*K+1 ≤ L := le_add_of_nonneg_right hE.le
  have he : E < J*(L-6*K) := by
    have hh : E < L-6*K := by unfold L; linarith only [hK]
    exact hh.trans_le (le_mul_of_one_le_left (hE.trans hh).le hJ)
  refine ⟨J,hJ,L,hL,?_⟩
  intro t ht y v I
  have hs := residual_smooth (d.component_smooth I) y
  have hc : ContinuousOn (Function.uncurry (residual (component u I) y))
      (Ici 0 ×ˢ univ) :=
    (d.component_continuous I).sub (continuousOn_const.add
      (continuousOn_const.inner (𝕜 := ℝ) (continuous_snd.continuousOn.sub continuousOn_const)))
  refine InitialBarrier.affine y hK.le hJ hL he (fun t ht => d.frame_upper _ ht.1)
    hc (fun t ht => (OrderedInitial.regular hs ht).1) (fun t ht => (OrderedInitial.regular hs ht).2) ?_ ?_ ?_ t ht v
  · intro t ht v
    rw [d.residual_equation I ht.1]
    exact d.force_lower I ht.1 v
  · intro v
    have hx := InitialCoupling.taylor hK (d.initial_diff I) (d.initial_slope I)
      (fun z i j => d.initial (i::j::List.ofFn I) (by simp) z) y (v-y)
    rw [add_sub_cancel] at hx
    rw [InitialBernstein.residual,← sub_sub,gradient_inner]
    exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
  · intro t ht v
    have hh : |D (v-y) (component u I 0) y| ≤ 3*K*‖v-y‖ :=
      InitialCoupling.apply_le _ (fun i => d.initial (i::List.ofFn I) (by simp) y) _
    rw [InitialBernstein.residual,← sub_sub,gradient_inner,mul_add,mul_one]
    refine (abs_sub _ _).trans (add_le_add ?_ (hh.trans
      (mul_le_mul_of_nonneg_right (by unfold J; linarith only [hK]) (norm_nonneg _))))
    exact (abs_sub _ _).trans ((add_le_add (d.prior t ht.1 (List.ofFn I) (by simp) v)
      (d.initial (List.ofFn I) (by simp) y)).trans (by unfold J; linarith only [hK]))

theorem mid_center (hR : 0 < R) :
    ∃ A > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ y, ‖y‖ ≤ R → mid k u y t y ≤ A*t := by
  obtain ⟨J,hJ,L,hL,hr⟩ := d.affine
  have hK := d.Kpos
  have hj := zero_lt_one.trans_le hJ
  have hc := count_pos k
  have hc' := count_pos (k+1)
  have he := cost_pos k hK
  obtain ⟨D,hD,hd⟩ := d.mid_evolution (show 0 < R+1 by positivity)
  have hp := rate_pos d.cpos (show 0 < R+1 by positivity)
  obtain ⟨A,hA,ha⟩ := compare (mul_pos zero_lt_two hp) hK
    (by positivity : 0 ≤ count k * J^2) hL hD.le
    (by positivity : 0 ≤ count k * (2*J * cost k K))
    (by positivity : 0 ≤ count (k+1)*(2*K)^2)
  refine ⟨A,hA,?_⟩
  intro T hT y hy
  have hv (v : Velocity) (hx : ‖v-y‖ ≤ 1) : ‖v‖ ≤ R+1 := by
    linarith only [hy,hx,norm_sub_norm_le v y]
  have ht' (t : ℝ) (ht : t ∈ Ioc 0 T) : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.trans hT.2⟩
  have hm := d.mid_smooth y
  have hl := d.low_smooth y
  refine ha hT.1 hT.2 y σ (mid k u y) (low k u y) hm.continuousOn hl.continuousOn
    (fun t ht => ⟨(OrderedInitial.regular hm ht).1,(OrderedInitial.regular hl ht).1⟩)
    (fun t ht v => ⟨(OrderedInitial.regular hm ht).2 v,(OrderedInitial.regular hl ht).2 v⟩)
    (fun t ht v => ⟨mid_nonneg _ _ _ _ _,d.mid_bound ht.1.le _ _⟩) ?_ ?_ ?_
    (fun t ht => d.frame_upper _ ht.1)
  · intro t ht v hx
    exact (hd t ht.1 y v (hv v hx)).trans (add_le_of_nonpos_left
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (square_nonneg _ _ _)))
  · exact fun t ht v hx => d.low_evolution ht.1 y (hv v hx) (hr t (ht' t ht) y v)
  · intro t ht v
    refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,?_⟩
    rw [mul_assoc]
    refine sum_bound (f := fun I => residual (component u I) y t v ^ 2) fun I => ?_
    simpa only [sq_abs,mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (hr t (ht' t ht) y v I) 2

theorem mid_local (hR : 0 < R) :
    ∃ J > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ y, ‖y‖ ≤ R → ∀ v,
      mid k u y t v ≤ J * (‖v-y‖^2 + t) := by
  obtain ⟨A,hA,ha⟩ := d.mid_center (show 0 < R+1 by positivity)
  have hK := d.Kpos
  have hc := count_pos (k+1)
  let J := 2*A + count (k+1)*(2*(3*K)^2 + (2*K)^2)
  refine ⟨J,by unfold J; positivity,?_⟩
  intro t ht y hy v
  have hJ : count (k+1)*(2*K)^2 ≤ J := by
    unfold J
    linarith only [hA,show 0 ≤ count (k+1) * (2*(3*K)^2) by positivity]
  by_cases hx : 1 ≤ ‖v-y‖
  · exact (d.mid_bound ht.1.le y v).trans (hJ.trans (le_mul_of_one_le_right
      (by unfold J; positivity) (le_add_of_le_of_nonneg (one_le_pow₀ hx) ht.1.le)))
  have hv : ‖v‖ ≤ R+1 := by linarith only [hy,hx,norm_sub_norm_le v y]
  have hi (I : Index (k+1)) :
      offset u y I t v ^ 2 ≤ 2 * offset u v I t v ^ 2 + 2*(3*K)^2 * ‖v-y‖^2 := by
    have hd : Differentiable ℝ (component u I 0) := d.jets _ (by simp)
    obtain ⟨s,_,he⟩ := InitialCoupling.mean hd y (v-y)
    rw [add_sub_cancel] at he
    have hb : |component u I 0 v - component u I 0 y| ≤ 3*K*‖v-y‖ := by
      rw [he]
      exact InitialCoupling.apply_le _
        (fun i => d.initial (i::List.ofFn I) (by simp) _) _
    have hx' := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs,mul_pow] at hx'
    unfold offset
    nlinarith only [hx',sq_nonneg (component u I t v - component u I 0 v -
      (component u I 0 v - component u I 0 y))]
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hm
  have ht' := ht.1
  refine hm.trans ?_
  change 2 * mid k u v t v + count (k+1) * _ ≤ _
  unfold J
  linarith only [ha t ht v hv,show 0 ≤ A * ‖v-y‖^2 by positivity,
    show 0 ≤ count (k+1)*(2*K)^2 * ‖v-y‖^2 by positivity,
    show 0 ≤ count (k+1)*(2*(3*K)^2+(2*K)^2)*t by positivity]

end FengWangKac.OrderedInitial.Data
