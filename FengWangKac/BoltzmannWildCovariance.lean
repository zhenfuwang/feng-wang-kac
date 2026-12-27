import FengWangKac.BoltzmannQuadraticIdentification

/-! # The exact covariance and trace of the Maxwell solution -/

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
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

theorem HasEnergy.trace (h : HasEnergy μ) (u : OrthonormalBasis (Fin 3) ℝ Velocity) :
    ∑ i, secondForm μ (u i) = 3*temperature μ := by
  unfold secondForm temperature
  rw [← integral_finset_sum _ (fun i _ => h.inner_squared (u i))]
  simp_rw [u.sum_sq_inner_left]
  ring

theorem HasEnergy.trace_anisotropy (h : HasEnergy μ) (u : OrthonormalBasis (Fin 3) ℝ Velocity) :
    ∑ i, anisotropy μ (u i) = 0 := by
  simp only [anisotropy,u.norm_eq_one,one_pow,mul_one,Finset.sum_sub_distrib,h.trace u,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,sub_self]

variable [IsProbabilityMeasure μ]

/-- The second moment in each direction is obtained by identification at zero,
without differentiating the collision integral in the frequency variable. -/
theorem LaplaceBound.wild_covariance (h : LaplaceBound μ τ) (hb : b.Cutoff)
    (ha : 0 < a) (ht : 0 ≤ t) (ξ : Velocity) :
    secondForm (wildCurve b μ t ∗ thermalLaw ha) ξ =
      (a+temperature μ)*‖ξ‖^2 + relaxation b t * anisotropy μ ξ := by
  haveI := wild_prob (μ := μ) hb ht
  have he := ((h.wild hb ht).smooth ha).identify_quadratic
    (fun ξ => le_trans (by positivity) (quadratic_floor b a μ ht ξ))
    (quadratic_smul b a μ t) (h.wild_cubic hb ha ht) ξ
  rw [he,quadraticProfile]
  ring

theorem LaplaceBound.wild_temperature (h : LaplaceBound μ τ) (hb : b.Cutoff)
    (ha : 0 < a) (ht : 0 ≤ t) :
    temperature (wildCurve b μ t ∗ thermalLaw ha) = a + temperature μ := by
  haveI := wild_prob (μ := μ) hb ht
  let u := EuclideanSpace.basisFun (Fin 3) ℝ
  have he := ((h.wild hb ht).smooth ha).finite_energy.trace u
  simp only [h.wild_covariance hb ha ht,u.norm_eq_one,one_pow,mul_one,
    Finset.sum_add_distrib,← Finset.mul_sum,h.finite_energy.trace_anisotropy u,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
  linarith only [he]

theorem LaplaceBound.smoothed_covariance (h : LaplaceBound μ τ) (hb : b.Cutoff)
    (ha : 0 < a) (ξ : Velocity) :
    secondForm (μ ∗ thermalLaw ha) ξ = a*‖ξ‖^2 + secondForm μ ξ := by
  have he := h.wild_covariance hb ha le_rfl ξ
  rw [wild_zero,relaxation,mul_zero,exp_zero,anisotropy] at he
  linarith only [he]

theorem LaplaceBound.covariance_law (h : LaplaceBound μ τ) (hb : b.Cutoff)
    (ha : 0 < a) (ht : 0 ≤ t) (ξ : Velocity) :
    anisotropy (wildCurve b μ t ∗ thermalLaw ha) ξ =
      relaxation b t * anisotropy (μ ∗ thermalLaw ha) ξ := by
  have he := h.wild_temperature hb ha le_rfl
  rw [wild_zero] at he
  unfold anisotropy
  rw [h.wild_covariance hb ha ht,h.wild_temperature hb ha ht,h.smoothed_covariance hb ha,he,
    anisotropy]
  ring

end FengWangKac.Boltzmann
