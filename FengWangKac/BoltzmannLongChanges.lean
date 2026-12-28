import FengWangKac.BoltzmannLongTest

/-! # Unbounded collision increments under a bounded frequency kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def capTest (ψ : Velocity → ℝ) (j : ℕ) (v : Velocity) :=
  if ‖ψ v‖ ≤ j then ψ v else 0

theorem capTest_bound (ψ : Velocity → ℝ) (j : ℕ) (v : Velocity) :
    ‖capTest ψ j v‖ ≤ j := by
  unfold capTest
  split_ifs with h
  · exact h
  simp

theorem QuadraticTest.cap (h : QuadraticTest ψ K) (j : ℕ) : QuadraticTest (capTest ψ j) K := by
  refine ⟨Measurable.ite (measurableSet_le h.measurable.norm measurable_const)
    h.measurable measurable_const,h.nonneg,fun v => ?_⟩
  unfold capTest
  split_ifs
  · exact h.bound v
  rw [norm_zero]
  exact mul_nonneg h.nonneg (linearEnergy_pos _).le

theorem capTest_eventually (ψ : Velocity → ℝ) (v : Velocity) :
    ∀ᶠ j in atTop, capTest ψ j v = ψ v := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖ψ v‖)]
    with j hj
  exact if_pos hj

theorem capChange_eventually (ψ : Velocity → ℝ) (x : Event) :
    ∀ᶠ j in atTop, collisionChange (capTest ψ j) x = collisionChange ψ x := by
  filter_upwards [capTest_eventually ψ (after x).1,capTest_eventually ψ (after x).2,
    capTest_eventually ψ (before x).1,capTest_eventually ψ (before x).2]
    with j ha hb hc hd
  rw [collisionChange,ha,hb,hc,hd,collisionChange]

theorem QuadraticTest.change (h : QuadraticTest ψ K) (x : Event) :
    ‖collisionChange ψ x‖ ≤ 4*K*pairSize (before x) := by
  have he : pairSize (after x) = pairSize (before x) := by
    rw [pairSize,pairSize,after,before,energy_outgoing]
  have hl (p : Pair) := (h.bound p.1).trans (mul_le_mul_of_nonneg_left (pairSize_left p) h.nonneg)
  have hr (p : Pair) := (h.bound p.2).trans (mul_le_mul_of_nonneg_left (pairSize_right p) h.nonneg)
  have ha := hl (after x)
  have hb := hr (after x)
  rw [he] at ha hb
  refine (norm_sub_le _ _).trans ?_
  exact le_trans (add_le_add (norm_sub_le _ _) le_rfl)
    (le_trans (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
      (by linarith only [ha,hb,hl (before x),hr (before x)]))

def weightedDensity (f : Velocity → ℝ) (v : Velocity) := linearEnergy v * f v

theorem QuadraticTest.weighted (h : QuadraticTest ψ K) (hf : PositiveDensity f) (x : Event) :
    ‖product f f (before x) * collisionChange ψ x‖ ≤
      4*K * product (weightedDensity f) (weightedDensity f) (before x) := by
  rw [norm_mul,Real.norm_of_nonneg (product_pos hf _).le]
  have he := (h.change x).trans (mul_le_mul_of_nonneg_left
    (pairSize_mul (before x).1 (before x).2) (mul_nonneg (by norm_num) h.nonneg))
  refine (mul_le_mul_of_nonneg_left he (product_pos hf _).le).trans_eq ?_
  unfold product weightedDensity
  ring

end LongTime

end FengWangKac.Boltzmann
