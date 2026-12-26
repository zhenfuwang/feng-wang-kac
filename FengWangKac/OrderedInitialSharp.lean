import FengWangKac.OrderedInitialCoupled
import FengWangKac.InitialVectorDifference

/-!
# The sharp short-time order estimate

Combining the rough local bound and the coupled increments propagates
the initial velocity weight up to a factor depending only on the
tensor dimension. The time window may depend on the ball.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein Ordered
open InitialDifference (diff coupled)

variable {k : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {K c M t R B D l L G P A : ℝ} {b : DiffusionFrame} {x h : Velocity}

def sumCost (k : ℕ) (M B : ℝ) :=
  let X := count k * (2 * (9*M) * B)
  X + X^2

private theorem sum_estimate (p q r : Index k → ℝ) (hM : 0 < M)
    (hp : ∀ i, |p i| ≤ 9*M*‖h‖^2) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ i, |q i| ≤ B * (‖h‖^2+√(∑ i, r i))) :
    (∑ i, (2*p i*q i - 2*r i)) ≤ sumCost k M B * ‖h‖^4 := by
  let X := count k * (2 * (9*M) * B)
  let Z := ∑ i, r i
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => hr i
  have hs (i) : 2*p i*q i ≤ 2*(9*M*‖h‖^2) * (B*(‖h‖^2+√Z)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hp i) zero_le_two) (hq i)
      (abs_nonneg _) (by positivity)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  refine (sub_le_sub (sum_bound hs) le_rfl).trans ?_
  change count k * (2*(9*M*‖h‖^2) * (B*(‖h‖^2+√Z))) - 2*Z ≤ (X+X^2)*‖h‖^4
  have he := sq_nonneg (X*‖h‖^2 - √Z)
  have hn := sq_nonneg (X*‖h‖^2)
  unfold X at *
  linarith only [he,hn,sq_sqrt hZ,hZ]

namespace Data
variable (d : Data k u σ K c)
include d

theorem comparison_data (hl : 0 < l) (hL : 0 < L) (hG : 0 < G) (hR : 0 < R)
    (hg : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hM : 0 < M) (dm : ∀ t ∈ Ioc (0:ℝ) 1, DifferenceData k M R (u t) (σ t)) :
    ∃ D > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ x h : Velocity, ‖x‖ ≤ R → ‖h‖ ≤ 1 →
      InitialVectorDifference.ComparisonData (ι := Index k) (component u) D t x h := by
  obtain ⟨B,hB,hh⟩ := initial_coupling hl hL hG hR
  have hK := d.Kpos
  let Q := coupledCost k M (rate c R) B
  let D := max (3*K) (max B (sumCost k M Q))
  have h₁ : 3*K ≤ D := le_max_left _ _
  have h₂ : B ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : sumCost k M Q ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,hB.trans_le h₂,?_⟩
  intro t ht x h hx hh'
  have hm := dm t ht
  obtain ⟨b,hb,he⟩ := hh hm.smooth (hg t ht.1.le) (hgrad t ht.1.le)
    (d.classical.factor _ ht.1) x h hx hh'
  have ht' := InitialCoupling.trace_bound d.classical ht.1 hK
    (fun v p => by rw [← d.classical.factor t ht.1]; exact d.upper t ht.1 v p) x
  refine ⟨σ t x,b,ht'.trans h₁,hb.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)),?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ ‖h‖^4))
  exact sum_estimate (fun I => diff (component u I t) x h)
    (fun I => deriv (fun s => diff (component u I s) x h) t -
      coupled (component u I t) (σ t x) b x h)
    (fun I => ∑ j, line (component u I t) x h (σ t x j) (b j) ^ 2)
    hM (fun I => hm.lower hx hh' (List.ofFn I) (by simp))
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (d.residual_bound ht.1 hR hx hh' hm hB hb he)

theorem directional (hl : 0 < l) (hL : 0 < L) (hG : 0 < G) (hA : 0 < A)
    (hg : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hi : DensityBounds (k+2) A (u 0))
    (hP : 0 < P) (hb : Differential (k+2) P u σ) (hR : 0 < R) :
    ∃ δ > (0:ℝ), ∀ t, 0 < t → t ≤ δ → ∀ x, ‖x‖ ≤ R →
      ∀ p : Velocity, ‖p‖ = 1 → ∀ I : Index k, |directionalSecond (component u I t) x p| ≤
        2 * (count k + 1) * (9*A*bracket x^(k+2)*u 0 x) := by
  obtain ⟨M,hM,hm⟩ := d.local_bound hl hL hG.le hg hgrad hP hb (R+1+1)
  have hK := d.Kpos
  have dm (t) (ht : t ∈ Ioc (0:ℝ) 1) : DifferenceData k (M+K) (R+1) (u t) (σ t) :=
    ⟨by positivity,smooth_space d.smooth ht.1,d.regular t ht.1,
      fun I hI v hv => (hm t ht I hI v hv).trans (le_add_of_nonneg_right hK.le),
      fun I hp hI i j v => (d.coefficient _ ht.1 I hp hI i j v).trans
        (le_add_of_nonneg_left hM.le)⟩
  obtain ⟨D,hD,hc⟩ := d.comparison_data hl hL hG (by positivity : 0 < R+1)
    hg hgrad (by positivity) dm
  let J := fun x => 9*A*bracket x^(k+2)*u 0 x
  have hi' : Continuous (u 0) :=
    d.classical.continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨show (0:ℝ) ≤ 0 from le_rfl,mem_univ _⟩)
  have hj : Continuous J := by unfold J bracket; fun_prop
  have hp (x : Velocity) : 0 < J x := by
    have := bracket_pos x
    have := (hg 0 le_rfl).pos x
    unfold J
    positivity
  exact InitialVectorDifference.propagate (g := fun I : Index k => component u I)
    hR zero_lt_one hD (by positivity : 0 ≤ 9*(M+K)) hj hp d.component_continuous
    (fun I t ht => smooth_space (d.component_smooth I) ht)
    (fun I _ ht => d.component_time I ht) d.initial_diff (initial_gradient d)
    (initial_hessian d hi) (fun t ht => (dm t ht).hessian) hc

end Data
end FengWangKac.OrderedInitial
