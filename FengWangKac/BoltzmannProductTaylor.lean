import FengWangKac.BoltzmannLocalTaylor

/-! # Cancellation of the linear terms for two opposite displacements of a pair -/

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

variable {g' : Velocity → ℝ}

def pairIncrement (f g : Velocity → ℝ) (p : Pair) (z : Velocity) :=
  f (p.1+z)*g (p.2-z) - f p.1*g p.2

def pairLinear (f g : Velocity → ℝ) (p : Pair) (z : Velocity) :=
  g p.2 * fderiv ℝ f p.1 z - f p.1 * fderiv ℝ g p.2 z

theorem pair_linear_bound (hf : LocalTaylor f p.1 C) (hg : LocalTaylor g' p.2 D)
    (z : Velocity) : |pairLinear f g' p z| ≤ 2*C*D*‖z‖ := by
  unfold pairLinear
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hg.value (hf.tangent z) (abs_nonneg _) hg.nonneg)
    (mul_le_mul hf.value (hg.tangent z) (abs_nonneg _) hf.nonneg)).trans_eq ?_
  ring

theorem pair_taylor (hf : LocalTaylor f p.1 C) (hg : LocalTaylor g' p.2 D)
    (hz : ‖z‖ ≤ 1) :
    |pairIncrement f g' p z - pairLinear f g' p z| ≤ 3*C*D*‖z‖^2 := by
  have he : pairIncrement f g' p z - pairLinear f g' p z =
      g' p.2*(f (p.1+z)-f p.1-fderiv ℝ f p.1 z) +
      f p.1*(g' (p.2+ -z)-g' p.2-fderiv ℝ g' p.2 (-z)) +
      (f (p.1+z)-f p.1)*(g' (p.2+ -z)-g' p.2) := by
    rw [pairIncrement,pairLinear,map_neg,sub_eq_add_neg p.2]
    ring
  have hn : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (add_le_add
    (mul_le_mul hg.value (hf.remainder z hz) (abs_nonneg _) hg.nonneg)
    (mul_le_mul hf.value (hg.remainder (-z) hn) (abs_nonneg _) hf.nonneg))
    (mul_le_mul (hf.increment z hz) (hg.increment (-z) hn) (abs_nonneg _)
      (mul_nonneg hf.nonneg (norm_nonneg _)))).trans_eq ?_
  rw [norm_neg]
  ring

theorem pair_taylor_sum (hf : LocalTaylor f p.1 C) (hg : LocalTaylor g' p.2 D)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |pairIncrement f g' p z + pairIncrement f g' p w| ≤
      C*D*(2*‖z+w‖ + 3*(‖z‖^2+‖w‖^2)) := by
  have he : pairIncrement f g' p z + pairIncrement f g' p w =
      pairLinear f g' p (z+w) + (pairIncrement f g' p z-pairLinear f g' p z) +
        (pairIncrement f g' p w-pairLinear f g' p w) := by
    simp only [pairLinear,map_add]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (pair_linear_bound hf hg _) (pair_taylor hf hg hz)))
    (pair_taylor hf hg hw)).trans_eq ?_)
  ring

end FengWangKac.Boltzmann
