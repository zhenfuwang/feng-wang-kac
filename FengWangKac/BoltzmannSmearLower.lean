import FengWangKac.BoltzmannGaussianMixture
import Mathlib.Analysis.Convex.Integral

/-! # Jensen lower bound for the Gaussian factor with a centered subgaussian shift -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

variable [IsProbabilityMeasure μ]

theorem LaplaceBound.shifted_energy (h : LaplaceBound μ τ) (v : Velocity) :
    Expected μ (fun w => ‖v-w‖^2) (‖v‖^2+3*τ) := by
  have hi := h.integrable.inner_const (𝕜 := ℝ) v
  have he (w : Velocity) : ‖v-w‖^2 = ‖v‖^2+‖w‖^2-2*⟪w,v⟫_ℝ := by
    rw [norm_sub_sq_real,real_inner_comm w v]
    ring
  simp only [he]
  have hj : Integrable (fun w => ‖v‖^2+‖w‖^2) μ := (integrable_const (μ := μ) (‖v‖^2)).add h.integrable_energy
  refine ⟨hj.sub (hi.const_mul 2),?_⟩
  rw [integral_sub hj (hi.const_mul 2),integral_add (integrable_const _) h.integrable_energy,
    integral_const_mul,h.direction_zero]
  simpa using h.energy_le

def smearFloor (a τ : ℝ) := exp (-3*τ/(2*a)) * thermalScale a

theorem smearFloor_pos (ha : 0 < a) (τ : ℝ) : 0 < smearFloor a τ :=
  mul_pos (exp_pos _) (thermalScale_pos ha)

theorem LaplaceBound.smear_lower (h : LaplaceBound μ τ) (ha : 0 < a) (v : Velocity) :
    bell (smearFloor a τ) (1/(2*a)) v ≤ smear a μ v := by
  let d := 1/(2*a)
  have hd : 0 < d := by unfold d; positivity
  let H := fun w => -d*‖v-w‖^2
  have hi : Integrable (fun w => exp (H w)) μ := by
    refine Integrable.of_bound (by unfold H; fun_prop) 1 (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (sq_nonneg _))
  have he := h.shifted_energy v
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) (he.integrable.const_mul (-d)) hi
  rw [integral_const_mul] at hj
  have hk := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left he.le (neg_nonpos.mpr hd.le))).trans hj
  have hr : -d*(‖v‖^2+3*τ) = -3*τ/(2*a) + -d*‖v‖^2 := by unfold d; ring
  rw [hr,exp_add] at hk
  unfold smear thermal bell smearFloor
  rw [integral_const_mul,mul_comm _ (thermalScale a),mul_assoc]
  exact mul_le_mul_of_nonneg_left hk (thermalScale_pos ha).le

end FengWangKac.Boltzmann
