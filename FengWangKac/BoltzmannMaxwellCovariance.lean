import FengWangKac.BoltzmannThermalTest

/-! # Energy conservation and exact covariance after angular cutoff removal -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

theorem relaxation_angle_limit (hb : b.Folded) (t : ℝ) :
    Tendsto (fun ε => relaxation (angleCut b ε) t) (𝓝[>] (0:ℝ)) (𝓝 (relaxation b t)) :=
  (Real.continuous_exp.tendsto _).comp ((((angleCut_limit hb).const_mul 3).div_const 4).neg.mul_const t)

variable [IsProbabilityMeasure μ]

theorem maxwellLaw_test (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded) (ht : 0 ≤ t)
    (hm : Measurable ψ) (hi : Integrable ψ (thermalLaw (add_pos_of_pos_of_nonneg ha h.nonnegative))) :
    Tendsto (fun ε => ∫ v, ψ v ∂(wildCurve (angleCut b ε) μ t ∗ thermalLaw ha))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ v, ψ v ∂maxwellLaw b a μ t)) := by
  refine ((maxwellApproximation h ha hb ht).thermal _ hm hi).congr' ?_
  filter_upwards [eventually_good_cut hb] with ε he
  rw [wildDensity_law he.cutoff ha ht]

theorem maxwellLaw_centered (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (ht : 0 ≤ t) : (∫ v, v ∂maxwellLaw b a μ t) = 0 := by
  haveI := maxwellLaw_prob h ha hb ht
  exact (maxwellLaw_laplace h ha hb ht).centered

theorem maxwellLaw_temperature (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (ht : 0 ≤ t) : temperature (maxwellLaw b a μ t) = a + temperature μ := by
  have hi := (thermal_proxy (add_pos_of_pos_of_nonneg ha h.nonnegative)).integrable_energy
  refine tendsto_nhds_unique ((maxwellLaw_test h ha hb ht (by fun_prop) hi).div_const 3)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_good_cut hb] with ε he
  exact (h.wild_temperature he.cutoff ha ht).symm

theorem maxwellLaw_second (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (ht : 0 ≤ t) (ξ : Velocity) :
    secondForm (maxwellLaw b a μ t) ξ =
      (a+temperature μ)*‖ξ‖^2 + relaxation b t * anisotropy μ ξ := by
  have hi := (thermal_proxy (add_pos_of_pos_of_nonneg ha h.nonnegative)).finite_energy.inner_squared ξ
  refine tendsto_nhds_unique (maxwellLaw_test h ha hb ht (by fun_prop) hi)
    ((((relaxation_angle_limit hb t).mul_const _).const_add _).congr' ?_)
  filter_upwards [eventually_good_cut hb] with ε he
  exact (h.wild_covariance he.cutoff ha ht ξ).symm

theorem maxwellLaw_covariance (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (ht : 0 ≤ t) (ξ : Velocity) :
    anisotropy (maxwellLaw b a μ t) ξ = relaxation b t * anisotropy (maxwellLaw b a μ 0) ξ := by
  unfold anisotropy
  rw [maxwellLaw_second h ha hb ht,maxwellLaw_second h ha hb le_rfl,
    maxwellLaw_temperature h ha hb ht,maxwellLaw_temperature h ha hb le_rfl,
    show relaxation b 0 = 1 by simp [relaxation]]
  ring

end FengWangKac.Boltzmann
