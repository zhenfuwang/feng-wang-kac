import FengWangKac.OrderedInitialEnergy

/-! # Differential bounds for the two lower energies -/

noncomputable section
open Real Finset
open scoped ContDiff

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein InitialBernstein

def count (k : ℕ) : ℝ := Fintype.card (Index k)

theorem count_pos (k) : 0 < count k := by unfold count; positivity

theorem sum_bound {k : ℕ} {f : Index k → ℝ} {B : ℝ} (hb : ∀ i, f i ≤ B) :
    (∑ i, f i) ≤ count k * B := by
  simpa only [sum_const,card_univ,nsmul_eq_mul,count] using
    (sum_le_sum (s := univ) (fun i _ => hb i))

variable {k j : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {K c t R J L : ℝ} {v : Velocity}

def rate (c R : ℝ) := c / (R+1)^3

theorem rate_pos (hc : 0 < c) (hR : 0 < R) : 0 < rate c R := by
  unfold rate
  positivity

namespace Data
variable (d : Data k u σ K c)
include d

theorem frame_lower (ht : 0 < t) (hv : ‖v‖ ≤ R) (p : Velocity) :
    rate c R * ‖p‖^2 ≤ frameQuadratic (σ t v) p :=
  (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left d.cpos.le
    (pow_pos (bracket_pos v) _) (pow_le_pow_left₀ (bracket_pos v).le
      (InitialSecond.bracket_bound hv) 3)) (sq_nonneg _)).trans (d.lower _ ht v p)

theorem offset_bound (hj : j ≤ k+1) (ht : 0 ≤ t) (y : Velocity) (I : Index j) (v : Velocity) :
    |offset u y I t v| ≤ 2*K := by
  have he : (List.ofFn I).length ≤ k+1 := by simpa using hj
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (d.prior _ ht _ he v) (d.prior _ le_rfl _ he y))

theorem mid_bound (ht : 0 ≤ t) (y v : Velocity) :
    mid k u y t v ≤ count (k+1)*(2*K)^2 := by
  refine sum_bound (f := fun I => offset u y I t v ^ 2) fun I => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (d.offset_bound le_rfl ht y I v) 2

theorem low_evolution (ht : 0 < t) (y : Velocity) (hv : ‖v‖ ≤ R)
    (hb : ∀ I : Index k, |residual (component u I) y t v| ≤ J * (‖v-y‖^2+L*t)) :
    scoreOperator (σ t v) 0 (low k u y) t v ≤ -(2*rate c R) * mid k u y t v +
      count k * (2*J*cost k K) * (‖v-y‖^2+L*t) := by
  have hh := evolution (fun I : Index k => residual_smooth (d.component_smooth I) y)
    ht _ v (d.frame_lower ht hv)
  rw [d.low_gradient y v ht] at hh
  refine hh.trans ?_
  rw [neg_mul,add_comm,← sub_eq_add_neg,mul_assoc (count k)]
  refine sub_le_sub ?_ le_rfl
  refine sum_bound fun I => ?_
  rw [d.residual_equation I ht]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hb I) zero_le_two) (d.force_lower I ht v)
    (abs_nonneg _) (mul_nonneg zero_le_two ((abs_nonneg _).trans (hb I)))).trans_eq (by ring)

theorem mid_evolution (hR : 0 < R) :
    ∃ D > (0:ℝ), ∀ t, 0 < t → ∀ y v : Velocity, ‖v‖ ≤ R →
      scoreOperator (σ t v) 0 (mid k u y) t v ≤ -rate c R * orderedSquare (k+2) (u t) v + D := by
  let B := count (k+1) * (2*(2*K)*cost k K)
  have hK := d.Kpos
  have hB : 0 < B := by
    have := cost_pos k hK
    have := count_pos (k+1)
    unfold B
    positivity
  have hp := rate_pos d.cpos hR
  refine ⟨B+B^2/rate c R,by positivity,?_⟩
  intro t ht y v hv
  have he := evolution (fun I : Index (k+1) => d.offset_smooth y I) ht _ v (d.frame_lower ht hv)
  rw [mid_gradient (k := k) u y v t] at he
  let X := orderedSquare (k+2) (u t) v
  have hb (I : Index (k+1)) :
      2 * offset u y I t v * scoreOperator (σ t v) 0 (offset u y I) t v ≤
        2*(2*K)*cost k K*(√X+1) := by
    rw [d.offset_equation I ht]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc (2*(2*K))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (d.offset_bound le_rfl ht.le y I v) zero_le_two)
      (d.force_upper I ht v) (abs_nonneg _) (by positivity)
  have hs : B * √X ≤ rate c R * X + B^2/rate c R := by
    have hx := Real.sq_sqrt (square_nonneg (k+2) (u t) v)
    change (√X)^2 = X at hx
    have hq := sq_nonneg (rate c R * √X - B)
    have hq' := mul_nonneg (mul_nonneg hp.le hB.le) (sqrt_nonneg X)
    field_simp
    linarith only [hq,hq',congrArg (fun z => rate c R ^ 2 * z) hx]
  refine he.trans ((sub_le_sub (sum_bound hb) le_rfl).trans ?_)
  unfold B X at hs
  unfold B X
  linarith only [hs]

end Data
end FengWangKac.OrderedInitial
