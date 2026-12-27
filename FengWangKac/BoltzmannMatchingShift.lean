import FengWangKac.BoltzmannMatchingSmooth

/-! # Exchange symmetry and translations of the smoothed matching increment -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff

namespace Matching

theorem smooth_perm (R : ℝ) (ρ : Equiv.Perm (Fin n))
    (hp : ∀ Y, Φ (Y ∘ ρ) = Φ Y) (V : Configuration n) :
    smooth R Φ (V ∘ ρ) = smooth R Φ V := by
  unfold smooth
  rw [← (relabel_measurePreserving ρ).integral_comp' (fun Y =>
    tensorDensity SmoothProfile.kernel Y * Φ (V ∘ ρ + R⁻¹ • Y))]
  apply integral_congr_ae
  filter_upwards with Y
  rw [relabel_apply,tensorDensity_permute]
  exact congrArg (_ * ·) (hp (V+R⁻¹ • Y))

theorem smooth_impulse (hR : 0 < R) (Φ : Configuration n → ℝ) (V : Configuration n)
    (i j : Fin n) (z : Velocity) :
    smooth R Φ (V + impulse i j z) =
      kernelAverage i j (fun Y => Φ (V + R⁻¹ • Y)) ((-R) • z) := by
  have hu : R⁻¹ • impulse i j ((-R) • z) = -impulse i j z := by
    funext k
    simp only [Pi.smul_apply,Pi.neg_apply,impulse]
    split_ifs <;> simp [neg_smul,inv_smul_smul₀ hR.ne']
  unfold smooth kernelAverage
  rw [← integral_add_right_eq_self (fun Y => tensorDensity SmoothProfile.kernel Y *
    Φ (V + impulse i j z + R⁻¹ • Y)) (impulse i j ((-R) • z))]
  apply integral_congr_ae
  filter_upwards with Y
  rw [offset,smul_add,hu]
  congr 2
  abel

theorem swap_impulse (h : i ≠ j) (V : Configuration n) (z : Velocity) :
    (V + impulse i j z) ∘ Equiv.swap i j =
      V + impulse i j (V j - V i - z) := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [impulse,h.symm]
    abel
  by_cases hj : k = j
  · subst k
    simp [impulse,h.symm]
    abel
  simp [Equiv.swap_apply_of_ne_of_ne hi hj,impulse,hi,hj]

theorem average_deficit_symm (hR : 0 < R) (hE : Symmetric A₁)
    (h : i ≠ j) (V : Configuration n) (z : Velocity) :
    let H := fun Y => deficit i j A₁ (V+R⁻¹ • Y)
    kernelAverage i j H ((-R) • z) =
      kernelAverage i j H ((-R) • (V j - V i - z)) := by
  intro H
  have hp := smooth_perm R _ (deficit_swap hE i j) (V+impulse i j z)
  rw [swap_impulse h,smooth_impulse hR,smooth_impulse hR] at hp
  exact hp.symm

theorem observable_increment (hE : MeasurableSet A₁)
    (he : ∀ k, k ≠ i → k ≠ j → Ξ k = V k) (R : ℝ) :
    observable R A₁ Ξ - observable R A₁ V =
      smooth R (deficit i j A₁) Ξ - smooth R (deficit i j A₁) V := by
  have hd (X : Configuration n) : ‖deficit i j A₁ X‖ ≤ 2 :=
    (Real.norm_of_nonneg (deficit_bounds _ _ _ _).1).le.trans (deficit_bounds _ _ _ _).2
  have hi := smooth_integrable (n := n) (score_meas hE) (score_norm A₁) R
  have hj := smooth_integrable (deficit_meas hE _ _) hd R
  unfold observable smooth
  rw [← integral_sub (hi _) (hi _),← integral_sub (hj _) (hj _)]
  apply integral_congr_ae
  filter_upwards with Y
  have hu : residual i j A₁ (Ξ+R⁻¹ • Y) = residual i j A₁ (V+R⁻¹ • Y) :=
    residual_eq _ fun k hk hl => by simp [he _ hk hl]
  rw [deficit,deficit,hu]
  ring

end Matching

end FengWangKac.Boltzmann
