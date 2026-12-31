import FengWangKac.BoltzmannHSUaaEffort

/-! # Extracting a square bound from tests in the positive L² ball -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
open Metric

def DualBound (f : Velocity → ℝ) (K : ℝ) :=
  ∀ g : Velocity → ℝ, Measurable g → Expected volume (fun v => g v^2) 1 →
    (∀ v, 0 ≤ g v) → Expected volume (fun v => f v * g v) K

theorem scaled (h : DualBound f K) (hg : Measurable g) (hn : ∀ v, 0 ≤ g v)
    (hi : Integrable (fun v => g v^2)) (he : ∀ v, f v * g v = g v^2) :
    (∫ v, g v^2) ≤ K^2 := by
  let P := ∫ v, g v ^ 2
  have hp : 0 ≤ P := integral_nonneg fun v => sq_nonneg _
  rcases hp.eq_or_lt with hp|hp
  · exact hp.ge.trans (sq_nonneg _)
  have ha : 0 < √P := Real.sqrt_pos.mpr hp
  have hh : Expected volume (fun v => ((√P)⁻¹ * g v)^2) 1 := by
    simp only [mul_pow]
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hz := h _ (measurable_const.mul hg) hh
    (fun v => mul_nonneg (by positivity) (hn v))
  have hb := hz.le
  simp_rw [mul_left_comm (f _) _ (g _),he] at hb
  rw [integral_const_mul,inv_mul_le_iff₀ ha] at hb
  have ht : √P ≤ K :=
    le_of_mul_le_mul_left ((Real.mul_self_sqrt hp.le).trans_le hb) ha
  exact (Real.sq_sqrt hp.le).symm.trans_le (pow_le_pow_left₀ ha.le ht 2)

def trunc (f : Velocity → ℝ) (n : ℕ) :=
  (closedBall (0:Velocity) (n:ℝ) ∩ {v | f v ≤ n}).indicator f

theorem truncate_integrable (hm : Measurable f) (hn : ∀ v, 0 ≤ f v) (n : ℕ) :
    Integrable (fun v => trunc f n v ^ 2) := by
  have ht : Measurable (trunc f n) :=
    hm.indicator (measurableSet_closedBall.inter (measurableSet_le hm measurable_const))
  have hi : Integrable ((closedBall (0:Velocity) (n:ℝ)).indicator (fun _ => (n:ℝ)^2)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine hi.mono' (ht.pow_const _).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),trunc]
  by_cases hv : v ∈ closedBall (0:Velocity) (n:ℝ)
  · rw [indicator_of_mem hv]
    by_cases ha : f v ≤ n
    · rw [indicator_of_mem (show v ∈ closedBall (0:Velocity) (n:ℝ) ∩ {v | f v ≤ n} from ⟨hv,ha⟩)]
      exact pow_le_pow_left₀ (hn _) ha _
    rw [indicator_of_notMem (fun h => ha h.2)]
    simp only [zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [indicator_of_notMem hv,indicator_of_notMem (fun h => hv h.1)]
  simp

theorem square_of_dual (hm : Measurable f) (hn : ∀ v, 0 ≤ f v) (h : DualBound f K) :
    Expected volume (fun v => f v ^ 2) (K^2) := by
  refine expected_limit (V := fun n v => trunc f n v ^ 2)
    (fun n => ⟨truncate_integrable hm hn n,scaled h ?_ ?_ (truncate_integrable hm hn n) ?_⟩)
    (fun _ _ => sq_nonneg _) ?_
  · exact hm.indicator (measurableSet_closedBall.inter (measurableSet_le hm measurable_const))
  · exact indicator_nonneg fun v _ => hn v
  · intro v
    unfold trunc
    by_cases hv : v ∈ closedBall (0:Velocity) (n:ℝ) ∩ {v | f v ≤ n} <;> simp [hv,sq]
  filter_upwards with v
  obtain ⟨n,hn'⟩ := exists_nat_ge (max ‖v‖ (f v))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hnm
  obtain ⟨ha,hb⟩ := max_le_iff.mp (hn'.trans (Nat.cast_le.mpr hnm))
  have hv : v ∈ closedBall (0:Velocity) (m:ℝ) := mem_closedBall.mpr (by simpa)
  rw [trunc,indicator_of_mem (show v ∈ closedBall (0:Velocity) (m:ℝ) ∩ {v | f v ≤ m} from ⟨hv,hb⟩)]

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
