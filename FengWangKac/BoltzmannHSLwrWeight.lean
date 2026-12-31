import FengWangKac.BoltzmannHSLwrQuarter

/-! # Absorption of the fourth-moment increment by the Hardy cost -/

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

theorem square_rate (hγ : VerySoft γ) (hr : 0 ≤ r) :
    (r^γ * r^2)^2 ≤ 1 + (r^2)⁻¹ := by
  rcases hr.eq_or_lt with h|h
  · simp [← h]
  have he : r^γ * r^2 = r^(γ+2) := by rw [rpow_add h,rpow_two]
  rw [he]
  have hp := Real.rpow_nonneg hr (γ+2)
  rcases le_total r 1 with h₁|h₁
  · have hs : r^(γ+2) ≤ r⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge h h₁ (by linarith [hγ.1])
    exact (pow_le_pow_left₀ hp hs 2).trans (by rw [inv_pow]; linarith)
  have hs := Real.rpow_le_one_of_one_le_of_nonpos h₁ (show γ+2 ≤ 0 by linarith [hγ.2])
  exact (pow_le_pow_left₀ hp hs 2).trans (by simp; positivity)

theorem quartic_young (hγ : VerySoft γ) (hδ : 0 < δ) (p : Pair) :
    speed p^γ * (2 * speed p^2 * energy p) ≤
      2*δ*twoFourth p + (1+(speed p^2)⁻¹)/δ := by
  have he : energy p^2 ≤ 2 * twoFourth p := by
    unfold energy twoFourth
    nlinarith [sq_nonneg (‖p.1‖^2 - ‖p.2‖^2)]
  rw [← sub_le_iff_le_add',le_div_iff₀ hδ]
  linarith [sq_nonneg (δ*energy p - speed p^γ * speed p^2),
    square_rate hγ (speed_nonneg p),mul_le_mul_of_nonneg_left he (sq_nonneg δ)]

theorem quartic_weight (hγ : VerySoft γ) (hδ : 0 < δ) (hij : i ≠ j) (b : Angular)
    (V : Configuration n) (σ : Direction) :
    let p := extract i j V
    ‖full b γ (p,σ) * jumpDiff i j quartic V σ‖ ≤
      (2*δ*twoFourth p + (1+(speed p^2)⁻¹)/δ) *
        (b (dot (incoming p) σ)*arccos (dot (incoming p) σ)) := by
  intro p
  have hp : 0 ≤ twoFourth p := by unfold twoFourth; positivity
  have hb := b.nonneg (dot (incoming p) σ)
  have ht := arccos_nonneg (dot (incoming p) σ)
  rw [norm_mul,Real.norm_of_nonneg ((full b γ).nonneg _)]
  by_cases hz : speed p = 0
  · simp only [full,isotropic,hz,if_true,zero_mul]
    positivity
  refine (mul_le_mul_of_nonneg_left (quartic_jump hij V σ) ((full b γ).nonneg _)).trans ?_
  rw [full_eq hz]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (quartic_young hγ hδ p)
    (mul_nonneg hb ht))
  unfold cosine dot p
  ring

theorem quartic_step (hγ : VerySoft γ) (hδ : 0 < δ) (hij : i ≠ j) (hb : First b)
    (V : Configuration n) :
    let p := extract i j V
    ‖Boltzmann.step (full b γ) i j quartic V‖ ≤
      angularCost b * (2*δ*twoFourth p + (1+(speed p^2)⁻¹)/δ) := by
  intro p
  refine (norm_integral_le_of_norm_le
    ((hb.moment (incoming p)).const_mul _)
    (ae_of_all _ (quartic_weight hγ hδ hij b V))).trans_eq ?_
  rw [integral_const_mul,angularCost_eq,mul_comm]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
