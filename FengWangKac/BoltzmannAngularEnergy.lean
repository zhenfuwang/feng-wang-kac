import FengWangKac.BoltzmannReflectedLogBounds

/-! # The angular second moment at a given pair of velocities -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums

def angularEnergy (W : Rate) (p : Pair) :=
  ∫ σ, W (p,σ) * (speed p^2 * (1-dot (incoming p) σ)) ∂surface

theorem angularEnergy_nonneg (W : Rate) (p : Pair) : 0 ≤ angularEnergy W p :=
  integral_nonneg fun _ => mul_nonneg (W.nonneg _)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dot_le _ _)))

theorem angularEnergy_bound (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (p : Pair) (σ : Direction) :
    ‖W (p,σ) * (speed p^2 * (1-dot (incoming p) σ))‖ ≤
      radialFactor γ (speed p) * secondWeight b (dot (incoming p) σ) := by
  have hx := mul_nonneg (sq_nonneg (speed p)) (sub_nonneg.mpr (dot_le (incoming p) σ))
  exact (angular_density_bound (p := p) (σ := σ) hb hw (sq_nonneg _)
    (abs_of_nonneg hx).le).trans_eq (by rw [radialFactor,mul_comm (speed p^2)])

theorem angularEnergy_integrable (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    Integrable (fun σ => W (p,σ) * (speed p^2 * (1-dot (incoming p) σ))) surface := by
  refine ((b.second_integrable _).const_mul _).mono' ?_
    (ae_of_all _ (angularEnergy_bound hb hw p))
  exact (((W.measurable.comp (measurable_const.prodMk measurable_id)).mul
    (measurable_const.mul (measurable_const.sub (measurable_dot _))))).aestronglyMeasurable

theorem angularEnergy_le (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    angularEnergy W p ≤ radialFactor γ (speed p) * b.betaTwo := by
  rw [← b.second_integral (incoming p),← integral_const_mul]
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le
    ((b.second_integrable _).const_mul _) (ae_of_all _ (angularEnergy_bound hb hw p)))

theorem angularEnergy_control {g : Direction → ℝ} (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (hg : ∀ σ, W (p,σ) ≠ 0 → |g σ| ≤ D * speed p^2 * (1-dot (incoming p) σ)) :
    |∫ σ, W (p,σ) * g σ ∂surface| ≤ D * angularEnergy W p := by
  rw [angularEnergy,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((angularEnergy_integrable hb hw p).const_mul _) ?_
  filter_upwards with σ
  by_cases he : W (p,σ) = 0
  · simp [he]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (W.nonneg _)]
  exact (mul_le_mul_of_nonneg_left (hg σ he) (W.nonneg _)).trans_eq (by ring)

end FengWangKac.Boltzmann
