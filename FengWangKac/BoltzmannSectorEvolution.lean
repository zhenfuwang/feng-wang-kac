import FengWangKac.BoltzmannLocalMaster
import FengWangKac.BoltzmannWeakLinear

/-! # Exact consistency of particle evolutions under energy restriction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal

theorem WeakLinear.eq_flow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : Form E} {X : ℝ → E} (h : WeakLinear (-A.op) X)
    (hb : ∀ r, 0 ≤ r → ‖X r‖ ≤ M) (ht : 0 ≤ t) : X t = A.flow t (X 0) := by
  let Z := fun r => X r - A.flow r (X 0)
  have hd : WeakLinear (-A.op) Z := by
    intro z r hr
    have he := (A.derivative (X 0) r).inner ℝ (hasDerivAt_const r z)
    simp only [inner_zero_right,zero_add] at he
    simp only [Z,map_sub,inner_sub_left]
    exact (h z r hr).sub he.hasDerivWithinAt
  have hm (r : ℝ) (hr : 0 ≤ r) : ‖Z r‖ ≤ M + ‖X 0‖ :=
    (norm_sub_le _ _).trans (add_le_add (hb r hr) (A.contraction hr _))
  exact sub_eq_zero.mp (hd.zero hm (by simp [Z]) ht)

theorem restrict_continuous (K : ℝ) : Continuous (restrictEnergy (n := n) K) := by
  suffices h : LipschitzWith 1 (restrictEnergy (n := n) K) from h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : restrictEnergy K x - restrictEnergy K y = restrictEnergy K (x-y) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (restrictEnergy K x) (restrictEnergy K y),
      restrictEnergy_ae K x,restrictEnergy_ae K y,restrictEnergy_ae K (x-y),
      Lp.coeFn_sub x y] with V hv hx hy hz hh
    rw [hv,Pi.sub_apply,hx,hy,hz]
    by_cases h : V ∈ lowEnergy K n
    · simp only [indicator_of_mem h]
      exact hh.symm
    simp [h]
  simpa only [dist_eq_norm,he,NNReal.coe_one,one_mul] using restrict_norm K (x-y)

namespace LocalFrequency

theorem stable (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (hd : pairCap K n ≤ D) (x : State n) :
    restrictEnergy K ((h.form hn D).flow t x) =
      (h.form hn (pairCap K n)).flow t (restrictEnergy K x) := by
  let X := fun r => (h.form hn D).flow r x
  have hm (r : ℝ) (hr : 0 ≤ r) : ‖restrictEnergy K (X r)‖ ≤ ‖x‖ :=
    (restrict_norm K _).trans ((h.form hn D).contraction hr x)
  have hw : WeakLinear (-(h.form hn (pairCap K n)).op) (fun r => restrictEnergy K (X r)) := by
    intro y r _
    rw [ContinuousLinearMap.neg_apply,h.restrict_op]
    simp only [restrict_pairing]
    have hg := (Lp.memLp y).indicator (lowEnergy_sector K n).measurable
    have he := master_derivative hn (h D) x hg r
    rw [master_stable W hd,← master_restrict] at he
    exact he.hasDerivWithinAt
  simpa only [X,Form.flow_zero] using hw.eq_flow hm ht

theorem restrict_flow (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (K : ℝ) (x : State n) :
    restrictEnergy K (h.flow hn t x) =
      (h.form hn (pairCap K n)).flow t (restrictEnergy K x) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (((restrict_continuous K).tendsto _).comp (h.limit hn ht x)) tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop (pairCap K n)] with D hd using h.stable hn ht hd x

end LocalFrequency
end FengWangKac.Boltzmann
