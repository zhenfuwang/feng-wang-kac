import FengWangKac.BoltzmannLaplaceSlope
import FengWangKac.BoltzmannThermalGain

/-! # Centering, convolution, and the variance proxy of the smoothed measure -/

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

theorem LaplaceBound.integrable (h : LaplaceBound μ B) :
    Integrable (fun v => v) μ := by
  refine (h.integrable_energy.add (integrable_const (1:ℝ))).mono'
    aestronglyMeasurable_id (ae_of_all _ fun v => ?_)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖v‖-1)]

theorem LaplaceBound.direction_nonpos (h : LaplaceBound μ B) (ξ : Velocity) :
    (∫ v, ⟪v,ξ⟫_ℝ ∂μ) ≤ 0 := by
  let H := fun t : ℝ => exp (B*(t^2 * ‖ξ‖^2)/2)
  have hd : HasDerivAt H 0 0 := by
    simpa [H] using (((((hasDerivAt_pow 2 (0:ℝ)).mul_const (‖ξ‖^2)).const_mul B).div_const 2).exp)
  refine expected_slope (h.integrable.inner_const (𝕜 := ℝ) ξ) (by simp [H]) hd ?_
  filter_upwards with t
  simpa only [H,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] using
    h (t • ξ)

theorem LaplaceBound.direction_zero (h : LaplaceBound μ B) (ξ : Velocity) :
    (∫ v, ⟪v,ξ⟫_ℝ ∂μ) = 0 := by
  have hm := h.direction_nonpos (-ξ)
  simp only [inner_neg_right,integral_neg,neg_nonpos] at hm
  exact le_antisymm (h.direction_nonpos ξ) hm

theorem LaplaceBound.centered (h : LaplaceBound μ B) : (∫ v, v ∂μ) = 0 := by
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ h.integrable
  intro ξ
  simp_rw [real_inner_comm _ ξ]
  exact h.direction_zero ξ

theorem LaplaceBound.conv [IsProbabilityMeasure ν] (hμ : LaplaceBound μ B)
    (hν : LaplaceBound ν A) : LaplaceBound (μ ∗ ν) (B+A) := by
  intro ξ
  have hi := (hμ ξ).integrable.mul_prod (hν ξ).integrable
  have hI : Integrable (fun v => exp ⟪v,ξ⟫_ℝ) (μ ∗ ν) := by
    rw [Measure.conv,integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def,inner_add_left,exp_add]
    exact hi
  refine ⟨hI,?_⟩
  rw [integral_conv hI]
  simp_rw [inner_add_left,exp_add,integral_const_mul]
  rw [integral_mul_const,add_mul,add_div,exp_add]
  exact mul_le_mul (hμ ξ).le (hν ξ).le (integral_nonneg fun _ => (exp_pos _).le)
    (exp_pos _).le

theorem thermal_proxy (ha : 0 < a) : LaplaceBound (thermalLaw ha) a := by
  intro ξ
  have he := thermal_laplace ha 0 ξ
  rw [inner_zero_left,zero_add] at he
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (exp_pos _).ne'),he.le⟩

theorem LaplaceBound.smooth (h : LaplaceBound μ τ) (ha : 0 < a) :
    LaplaceBound (μ ∗ thermalLaw ha) (a+τ) := by
  rw [add_comm]
  exact h.conv (thermal_proxy ha)

end FengWangKac.Boltzmann
