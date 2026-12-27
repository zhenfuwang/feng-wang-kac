import FengWangKac.BoltzmannMaxwellMasterDual
import FengWangKac.BoltzmannPovznerMean

/-! # Laplace transforms on invariant particle sectors -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}

open Finset

def laplaceMean (F : Configuration n → ℝ) (Ξ : Configuration n) :=
  expectation F (laplaceTest Ξ)

theorem laplace_comm (V Ξ : Configuration n) : laplaceTest V Ξ = laplaceTest Ξ V :=
  congrArg exp (configDot_comm _ _)

theorem totalKinetic_collide (i j : Fin n) (V : Configuration n) (σ : Direction) :
    totalKinetic (collide i j V σ) = totalKinetic V := congrArg Prod.snd (conserved i j V σ)

theorem configDot_bound (V Ξ : Configuration n) :
    configDot V Ξ ≤ totalKinetic V + totalKinetic Ξ := by
  change _ ≤ (∑ i, ‖V i‖^2) + ∑ i, ‖Ξ i‖^2
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact (real_inner_le_norm _ _).trans (by
    nlinarith only [sq_nonneg (‖V i‖ - ‖Ξ i‖),sq_nonneg ‖V i‖,sq_nonneg ‖Ξ i‖])

theorem Sector.kinetic_cap (hs : Sector S R) (hv : V ∈ S) :
    totalKinetic V ≤ n*R^2 := by
  have hh := sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg (V i))
    (hs.bounded V hv i) 2)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

theorem Sector.laplace_cap (hs : Sector S R) (hv : V ∈ S) (Ξ : Configuration n) :
    laplaceTest Ξ V ≤ exp (n*R^2 + totalKinetic Ξ) :=
  exp_le_exp.mpr ((configDot_bound V Ξ).trans (add_le_add (hs.kinetic_cap hv) le_rfl))

theorem Sector.laplace_indicator (hs : Sector S R) (Ξ V : Configuration n) :
    ‖S.indicator (laplaceTest Ξ) V‖ ≤ exp (n*R^2 + totalKinetic Ξ) := by
  by_cases hv : V ∈ S
  · rw [indicator_of_mem hv,Real.norm_of_nonneg (show 0 ≤ laplaceTest Ξ V from (exp_pos _).le)]
    exact hs.laplace_cap hv Ξ
  rw [indicator_of_notMem hv,norm_zero]
  exact (exp_pos _).le

theorem Sector.laplace_test (hs : Sector S R) (Ξ : Configuration n) :
    MemLp (S.indicator (laplaceTest Ξ)) 2 :=
  memLp_supported (B := exp (n*R^2 + totalKinetic Ξ)) hs.measurable hs.finite
    ((continuous_laplaceTest Ξ).measurable.indicator hs.measurable).aestronglyMeasurable
    (ae_of_all _ fun V => by
      by_cases hv : V ∈ S
      · exact (hs.laplace_indicator Ξ V).trans_eq (indicator_of_mem hv (fun _ => exp (n*R^2 + totalKinetic Ξ))).symm
      simp [hv])

theorem SectorLaw.laplace_integrable (hx : SectorLaw S x) (hs : Sector S R)
    (Ξ : Configuration n) : Integrable (fun V => x V * laplaceTest Ξ V) :=
  hx.integrable_test (hs.laplace_test Ξ)

theorem SectorLaw.laplace_bound (hx : SectorLaw S x) (hs : Sector S R)
    (Ξ : Configuration n) : laplaceMean x Ξ ≤ exp (n*R^2 + totalKinetic Ξ) := by
  refine (integral_mono_ae (hx.laplace_integrable hs Ξ) (hx.integrable.mul_const (exp (n*R^2 + totalKinetic Ξ))) ?_).trans_eq ?_
  · filter_upwards [hx.support,hx.nonneg] with V hv hp
    by_cases h : x V = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hs.laplace_cap (hv h) Ξ) hp
  rw [integral_mul_const,hx.mass,one_mul]

end FengWangKac.Boltzmann
