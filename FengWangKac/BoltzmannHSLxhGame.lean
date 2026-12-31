import FengWangKac.BoltzmannHSLxhSteps

/-! # Value functions for the finite-dimensional selection problem -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

/-- The accumulated penalties select a single approximately consistent
solution from a distribution on one-particle laws. -/
structure Game (A : Coordinates H E) where
  T : ℝ
  M : ℝ
  η : ℝ
  L : ℝ
  G : E → ℝ
  horizon : 0 ≤ T
  fidelity : 0 ≤ M
  budget : 0 ≤ η
  slope : 0 ≤ L
  terminal : ∀ y, G y ∈ Icc (0:ℝ) 1
  modulus : ∀ y z, G y ≤ G z + L * ‖y-z‖

variable (P : Game A)

def Game.pay (s : ℝ) (z : E) (a : ℝ → H) : ℝ :=
  P.G (A.path a s z P.T) - P.M * (∫ t in s..P.T, A.error a s z t)
    - P.η * (∫ t in s..P.T, A.cost (a t))

def Game.value (s : ℝ) (z : E) := sSup (P.pay s z '' {a | Steps a})

theorem Game.pay_le (hs : s ≤ P.T) (z : E) (a : ℝ → H) : P.pay s z a ≤ 1 := by
  refine le_trans (sub_le_self _ (mul_nonneg P.budget
    (intervalIntegral.integral_nonneg hs fun t _ => A.nonneg _))) ?_
  exact (sub_le_self _ (mul_nonneg P.fidelity
    (intervalIntegral.integral_nonneg hs fun t _ => A.error_pos _ _ _ _))).trans
    (P.terminal _).2

theorem Game.le_value (hs : s ≤ P.T) (z : E) (ha : Steps a) : P.pay s z a ≤ P.value s z := by
  refine le_csSup ⟨1,?_⟩ ⟨a,ha,rfl⟩
  rintro _ ⟨a,_,rfl⟩
  exact P.pay_le hs z a

variable [Nonempty H]

theorem Game.value_le (s : ℝ) (z : E) (h : ∀ a, Steps a → P.pay s z a ≤ K) :
    P.value s z ≤ K := by
  refine csSup_le ⟨_,_,Steps.constant (Classical.arbitrary H),rfl⟩ ?_
  rintro _ ⟨a,ha,rfl⟩
  exact h a ha

theorem Game.value_end (z : E) : P.value P.T z = P.G z := by
  refine le_antisymm (P.value_le _ _ fun a _ => ?_) ?_
  · simp [Game.pay,Coordinates.path]
  simpa [Game.pay,Coordinates.path] using P.le_value le_rfl z (Steps.constant (Classical.arbitrary H))

def Game.lip := P.L + P.M * P.T

omit [NormedSpace ℝ E] [Nonempty H] in
theorem Game.lip_nonneg : 0 ≤ P.lip :=
  add_nonneg P.slope (mul_nonneg P.fidelity P.horizon)

theorem Game.value_lip (hs : s ∈ Icc 0 P.T) (z y : E) :
    P.value s z ≤ P.value s y + P.lip * ‖z-y‖ := by
  refine P.value_le _ _ fun a ha => ?_
  have hi := intervalIntegral.integral_mono_on hs.2 (A.error_int ha s y s P.T)
    ((A.error_int ha s z s P.T).add intervalIntegrable_const)
    (fun t _ => A.error_le a s y z t)
  rw [intervalIntegral.integral_add (A.error_int ha s z s P.T) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,norm_sub_rev y z] at hi
  have he := P.modulus (A.path a s z P.T) (A.path a s y P.T)
  rw [Coordinates.path,Coordinates.path,add_sub_add_right_eq_sub] at he
  refine le_trans ?_ (add_le_add (P.le_value hs.2 y ha) (le_refl _))
  unfold pay lip
  unfold Coordinates.path
  linarith [mul_le_mul_of_nonneg_left hi P.fidelity,
    mul_nonneg (mul_nonneg P.fidelity hs.1) (norm_nonneg (z-y))]

theorem Game.value_abs (hs : s ∈ Icc 0 P.T) (z y : E) :
    |P.value s z - P.value s y| ≤ P.lip * ‖z-y‖ := by
  refine abs_le.mpr ⟨?_,?_⟩
  · have h := P.value_lip hs y z
    rw [norm_sub_rev y z] at h
    linarith
  linarith [P.value_lip hs z y]

theorem Game.value_cont (hs : s ∈ Icc 0 P.T) : Continuous (P.value s) := by
  have h : LipschitzWith ⟨P.lip,P.lip_nonneg⟩ (P.value s) := by
    refine LipschitzWith.of_dist_le_mul fun z y => ?_
    rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
    exact P.value_abs hs z y
  exact h.continuous

end Transport
end FengWangKac.Boltzmann
