import FengWangKac.BoltzmannSurvival
import FengWangKac.BoltzmannCurveAE

/-! # Combining the initial lower bound with late Gaussian estimates for hard spheres -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}

structure SphereEvolution (u : ℝ → Velocity → ℝ) (E : ℝ) : Prop where
  measurable : Measurable (Function.uncurry u)
  kinetic : ∀ t, 0 ≤ t → KineticBound (u t) E
  equation : ∀ T, 0 ≤ T → SolvesCutoff (full hardSphere 1) u T

/-- Gaussian estimates used from the continuum theory. The positive-time
lower bound only starts at time one. -/
structure SphereEnvelopes (u : ℝ → Velocity → ℝ) (c₀ A₀ c₁ A₁ C a : ℝ) : Prop where
  pos₀ : 0 < c₀
  exp₀ : 0 < A₀
  pos₁ : 0 < c₁
  exp₁ : 0 < A₁
  amplitude : 0 < C
  decay : 0 < a
  initial : ∀ᵐ v ∂volume, bell c₀ A₀ v ≤ u 0 v
  late : ∀ t, 1 ≤ t → ∀ᵐ v ∂volume, bell c₁ A₁ v ≤ u t v
  upper : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ bell C a v

def sphereFloor (c₀ c₁ E : ℝ) := min (shortFloor c₀ E) c₁
def sphereExponent (A₀ A₁ : ℝ) := max (A₀+1) A₁

theorem bell_order (hC : 0 ≤ C) (hc : c ≤ C) (ha : a ≤ A) (v : Velocity) :
    bell c A v ≤ bell C a v :=
  mul_le_mul hc (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg ha) (sq_nonneg _))) (exp_pos _).le hC

theorem SphereEvolution.lower (hu : SphereEvolution u E)
    (h : SphereEnvelopes u c₀ A₀ c₁ A₁ C a) (ht : 0 ≤ t) :
    ∀ᵐ v ∂volume, bell (sphereFloor c₀ c₁ E) (sphereExponent A₀ A₁) v ≤ u t v := by
  rcases le_total 1 t with h₁|h₁
  · filter_upwards [h.late t h₁] with v hv
    exact (bell_order h.pos₁.le (min_le_right _ _) (le_max_right _ _) v).trans hv
  filter_upwards [h.initial,hu.equation t ht] with v hi he
  exact (bell_order (shortFloor_pos h.pos₀ E).le (min_le_left _ _) (le_max_left _ _) v).trans
    (short_floor h.pos₀ ⟨ht,h₁⟩ v hi (fun r hr => hu.kinetic r hr.1) he)

theorem SphereEvolution.gaussian (hu : SphereEvolution u E)
    (h : SphereEnvelopes u c₀ A₀ c₁ A₁ C a) :
    GaussianBoundsAE u (sphereFloor c₀ c₁ E) C a (sphereExponent A₀ A₁) := by
  refine ⟨lt_min (shortFloor_pos h.pos₀ E) h.pos₁,h.amplitude,h.decay,
    lt_of_lt_of_le (add_pos h.exp₀ one_pos) (le_max_left _ _),hu.measurable,
    fun t ht => (hu.kinetic t ht).mass,fun t ht => ?_⟩
  exact (hu.lower h ht).and (h.upper t ht)

end FengWangKac.Boltzmann
