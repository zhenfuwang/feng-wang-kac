import FengWangKac.BoltzmannHSLwrCompact

/-! # Quartic collision increments from the second angular invariant -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

def quartic (V : Configuration n) := ∑ i, ‖V i‖^4

def twoFourth (p : Pair) := ‖p.1‖^4 + ‖p.2‖^4

theorem twoFourth_angle (p : Pair) (σ : Direction) :
    twoFourth (outgoing p σ) =
      energy p ^ 2 / 2 + 2 * speed p ^ 2 * ⟪center p,(σ : Velocity)⟫_ℝ ^ 2 := by
  have he : ‖(outgoing p σ).1‖^2 + ‖(outgoing p σ).2‖^2 = energy p := energy_outgoing _ _
  have hd : ‖(outgoing p σ).1‖^2 - ‖(outgoing p σ).2‖^2 =
      2 * speed p * ⟪center p,(σ : Velocity)⟫_ℝ := by
    simp only [outgoing,assemble,norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right]
    ring
  have h := congrArg (· ^ 2) hd
  have h' := congrArg (· ^ 2) he
  unfold twoFourth
  linarith

theorem projection_difference (v : Velocity) (e d : Direction) :
    |⟪v,(e : Velocity)⟫_ℝ ^ 2 - ⟪v,(d : Velocity)⟫_ℝ ^ 2| ≤
      2 * ‖v‖^2 * arccos (dot d e) := by
  rw [sq_sub_sq,abs_mul]
  have ha := (abs_add_le _ _).trans (add_le_add
    (abs_real_inner_le_norm v (e : Velocity)) (abs_real_inner_le_norm v (d : Velocity)))
  simp only [unit_norm,mul_one] at ha
  have hb : |⟪v,(e : Velocity)⟫_ℝ - ⟪v,(d : Velocity)⟫_ℝ| ≤
      ‖v‖ * arccos (dot d e) := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_rev _ _).trans_le (Fisher.Weighted.chord_le_angle _ _)) (norm_nonneg _))
  exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem quartic_jump (hij : i ≠ j) (V : Configuration n) (σ : Direction) :
    let p := extract i j V
    ‖jumpDiff i j quartic V σ‖ ≤
      2 * speed p ^ 2 * energy p * arccos (dot (incoming p) σ) := by
  intro p
  have he : jumpDiff i j quartic V σ = twoFourth (outgoing p σ) - twoFourth p := by
    rw [jumpDiff,quartic,quartic,sum_collide (fun v => ‖v‖^4) hij,
      decompose_sum (fun v => ‖v‖^4) hij,add_sub_add_right_eq_sub]
    rfl
  have h := twoFourth_angle p (incoming p)
  rw [outgoing_incoming] at h
  rw [he,twoFourth_angle,h,add_sub_add_left_eq_sub,← mul_sub,norm_mul,
    Real.norm_of_nonneg (by positivity),Real.norm_eq_abs,mul_assoc (2*speed p ^ 2)]
  refine mul_le_mul_of_nonneg_left ((projection_difference _ _ _).trans ?_) (by positivity)
  have hp : 2*‖center p‖^2 ≤ energy p := by rw [energy_eq]; linarith [sq_nonneg (speed p)]
  exact mul_le_mul_of_nonneg_right hp (arccos_nonneg _)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
