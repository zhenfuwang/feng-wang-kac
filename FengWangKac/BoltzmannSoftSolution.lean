import FengWangKac.BoltzmannSoftError
import FengWangKac.BoltzmannCutoffReference

/-! # Regular probability solutions of the soft potential equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

/-- The strong form uses reflection in the incoming axis before angular integration. -/
structure SoftSolution (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T a m L : ℝ) : Prop where
  time : 0 ≤ T
  slice : ∀ t ∈ Icc 0 T, RegularSlice (u t) a m L
  integrable : ∀ v, IntervalIntegrable (fun t => softQ b γ (u t) v) volume 0 T
  equation : ∀ v, ∀ t ∈ Icc 0 T, u t v = u 0 v + ∫ r in (0:ℝ)..t, softQ b γ (u r) v

def freeze (u : ℝ → Velocity → ℝ) (T t : ℝ) := u (min T (max t 0))

theorem freeze_eq (u : ℝ → Velocity → ℝ) (ht : t ∈ Icc 0 T) : freeze u T t = u t := by
  rw [freeze,max_eq_left ht.1,min_eq_right ht.2]

namespace SoftSolution

theorem initial (h : SoftSolution b γ u T a m L) : RegularSlice (u 0) a m L :=
  h.slice 0 (left_mem_Icc.mpr h.time)

theorem continuous_time (h : SoftSolution b γ u T a m L) (v : Velocity) :
    ContinuousOn (fun t => u t v) (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (h.integrable v) left_mem_uIcc
  rw [uIcc_of_le h.time] at hc
  exact (continuousOn_const (c := u 0 v) |>.add hc).congr (h.equation v)

theorem curve (h : SoftSolution b γ u T a m L) :
    GaussianCurve (freeze u T) T (thermalScale a*m) (thermalScale a*L)
      (1/(2*a)) (1/(2*a)) := by
  have ht : ∀ t : ℝ, min T (max t 0) ∈ Icc 0 T :=
    fun t => ⟨le_min h.time (le_max_right _ _),min_le_left _ _⟩
  refine ⟨h.time,?_,fun t _ => (h.slice _ (ht t)).density,fun t _ => (h.slice _ (ht t)).bounds⟩
  refine measurable_uncurry_of_continuous_of_measurable (fun v => ?_)
    (fun t => (h.slice _ (ht t)).continuous.measurable)
  exact (h.continuous_time v).comp_continuous (continuous_const.min
    (continuous_id.max continuous_const)) ht

theorem frozen_equation (h : SoftSolution b γ u T a m L) (v : Velocity)
    (ht : t ∈ Icc 0 T) :
    freeze u T t v = freeze u T 0 v + ∫ r in (0:ℝ)..t, softQ b γ (freeze u T r) v := by
  rw [freeze_eq u ht,freeze_eq u (left_mem_Icc.mpr h.time),h.equation v t ht]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro r hr
  dsimp only
  rw [freeze_eq u ⟨hr.1,hr.2.trans ht.2⟩]

end SoftSolution

end FengWangKac.Boltzmann
