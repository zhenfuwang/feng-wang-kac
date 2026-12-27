import FengWangKac.BoltzmannInverseShift
import FengWangKac.BoltzmannDifferenceTest
import FengWangKac.BoltzmannWeakCurvature

/-! # Fourier tests with sharp frequency dependence in the curvature bound -/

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

variable {J : ℂ →L[ℝ] ℝ}

theorem wave_difference (ξ v w : Velocity) :
    ‖wave ξ v - wave ξ w‖ ≤ 2*‖ξ‖*‖v-w‖ := by
  have he : wave ξ v - wave ξ w = wave ξ w * (wave ξ (v-w)-1) := by
    rw [mul_sub,← wave_add,add_sub_cancel,mul_one]
  rw [he,norm_mul,wave_norm,one_mul]
  simpa only [neg_neg,norm_neg] using wave_shift ξ (-(v-w))

theorem wave_twice (ξ v w z : Velocity) :
    ‖(wave ξ (v+z)-wave ξ v)-(wave ξ (w+z)-wave ξ w)‖ ≤
      4*‖ξ‖^2*‖z‖*‖v-w‖ := by
  have he : (wave ξ (v+z)-wave ξ v)-(wave ξ (w+z)-wave ξ w) =
      (wave ξ v-wave ξ w)*(wave ξ z-1) := by
    rw [wave_add,wave_add]
    ring
  have hh : ‖wave ξ z-1‖ ≤ 2*‖ξ‖*‖z‖ := by simpa using wave_shift ξ (-z)
  rw [he,norm_mul]
  refine (mul_le_mul (wave_difference _ _ _) hh (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

def waveWeight (ξ : Velocity) := (1+2*‖ξ‖)^2

theorem wave_smooth (ξ : Velocity) : ContDiff ℝ 2 (wave ξ) := by
  change ContDiff ℝ 2 (fun v => Complex.exp (Complex.ofRealCLM (-⟪v,ξ⟫_ℝ)*Complex.I))
  simp_rw [real_inner_comm ξ _]
  exact ((Complex.ofRealCLM.contDiff.comp (innerSL ℝ ξ).contDiff.neg).mul
    (contDiff_const (c := Complex.I))).cexp

theorem wave_tests (hJ : ∀ z, ‖J z‖ ≤ ‖z‖) (ξ : Velocity) :
    TestBound (fun v => J (wave ξ v)) (waveWeight ξ) ∧
    Curvature (fun v => J (wave ξ v)) (4*‖ξ‖^2) := by
  let P := fun v => J (wave ξ v)
  have hd : ContDiff ℝ 2 P := J.contDiff.comp (wave_smooth ξ)
  have hh (v w z : Velocity) : ‖(P (v+z)-P v)-(P (w+z)-P w)‖ ≤ 4*‖ξ‖^2*‖z‖*‖v-w‖ := by
    unfold P
    rw [← map_sub,← map_sub J (wave ξ (w+z)),← map_sub]
    exact (hJ _).trans (wave_twice _ _ _ _)
  constructor
  · refine TestBound.of_differences hd (sq_nonneg _) ?_ ?_ ?_
    · intro v
      refine (hJ _).trans ?_
      rw [wave_norm]
      exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    · intro v w
      rw [← map_sub]
      refine ((hJ _).trans (wave_difference _ _ _)).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      unfold waveWeight
      nlinarith [norm_nonneg ξ]
    intro v w z
    refine (hh v w z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
    unfold waveWeight
    nlinarith [norm_nonneg ξ]
  intro w
  refine norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun v => ?_)
  have he := derivative_of_shift (hd.differentiable (by norm_num)) w (v-w)
  rw [add_sub_cancel] at he
  change ‖fderiv ℝ P v-fderiv ℝ P w‖ ≤ _
  rw [← he.fderiv]
  exact norm_fderiv_le_of_lip' ℝ (by positivity)
    (Eventually.of_forall fun u => hh u w (v-w))

end FengWangKac.Boltzmann
