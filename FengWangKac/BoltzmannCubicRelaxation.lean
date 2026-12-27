import FengWangKac.BoltzmannGaussianInitial

/-! # Third-order Fourier relaxation for the thermally smoothed Wild solution -/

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

def cubicConstant (a τ : ℝ) := max (initialCubic τ) (8*cubicSource a τ)

theorem cubicConstant_pos (a τ : ℝ) : 0 < cubicConstant a τ :=
  (initialCubic_pos τ).trans_le (le_max_left _ _)

variable [IsProbabilityMeasure μ]

theorem LaplaceBound.wild_cubic (h : LaplaceBound μ τ) (hb : b.Cutoff)
    (ha : 0 < a) (ht : 0 ≤ t) (ξ : Velocity) :
    ‖fourier (wildCurve b μ t ∗ thermalLaw ha) ξ - comparison b a μ t ξ‖ ≤
      cubicConstant a τ * fourierDecay b t * ‖ξ‖^3 := by
  refine ((wild_solution (μ := μ) hb).thermal hb ha).cubic hb ha h
    (le_max_right _ _) ?_ ht ξ
  intro η
  rw [wild_zero]
  exact (h.heated_initial ha b η).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem LaplaceBound.anisotropy_le (h : LaplaceBound μ τ) (ξ : Velocity) :
    |anisotropy μ ξ| ≤ 3*τ*‖ξ‖^2 := by
  have h₁ := h.finite_energy.second_le ξ
  have h₂ := mul_le_mul_of_nonneg_right h.temperature_le (sq_nonneg ‖ξ‖)
  have h₃ := mul_nonneg (temperature_nonneg μ) (sq_nonneg ‖ξ‖)
  unfold anisotropy
  exact abs_le.mpr ⟨by linarith only [h₂,h₃,secondForm_nonneg μ ξ],
    by linarith only [h₁,h₂,h₃]⟩

theorem LaplaceBound.comparison_thermal (h : LaplaceBound μ τ) (b : Angular)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (ξ : Velocity) :
    ‖comparison b a μ t ξ - thermalFactor (a+temperature μ) ξ‖ ≤
      (3*τ/2) * fourierDecay b t * ‖ξ‖^2 := by
  let y := (a+temperature μ)*‖ξ‖^2/2
  have hq : 0 ≤ quadraticProfile b a μ t ξ :=
    le_trans (by positivity) (quadratic_floor b a μ ht ξ)
  have hm := temperature_nonneg μ
  have hy : 0 ≤ y := by unfold y; positivity
  rw [comparison,gaussianWave,thermalFactor,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,neg_mul,neg_div,abs_sub_comm]
  refine (exp_floor_lipschitz hy hq).trans ?_
  rw [neg_zero,exp_zero,one_mul,show quadraticProfile b a μ t ξ - y =
    relaxation b t * anisotropy μ ξ / 2 by unfold quadraticProfile y; ring,
    abs_div,abs_mul,abs_of_pos (relaxation_pos b t),abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul (relax_le_decay b ht)
    (h.anisotropy_le ξ) (abs_nonneg _) (fourierDecay_pos _ _).le) (by norm_num)).trans_eq ?_
  ring

def relaxationWeight (a τ : ℝ) (ξ : Velocity) :=
  cubicConstant a τ * ‖ξ‖^3 + (3*τ/2) * ‖ξ‖^2

theorem LaplaceBound.wild_thermal (h : LaplaceBound μ τ) (hb : b.Cutoff)
    (ha : 0 < a) (ht : 0 ≤ t) (ξ : Velocity) :
    ‖fourier (wildCurve b μ t ∗ thermalLaw ha) ξ - thermalFactor (a+temperature μ) ξ‖ ≤
      fourierDecay b t * relaxationWeight a τ ξ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (comparison b a μ t ξ) _).trans
    ((add_le_add (h.wild_cubic hb ha ht ξ) (h.comparison_thermal b ha.le ht ξ)).trans_eq ?_)
  unfold relaxationWeight
  ring

end FengWangKac.Boltzmann
