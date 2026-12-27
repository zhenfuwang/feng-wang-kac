import FengWangKac.BoltzmannMatchingJump

/-! # Isolation of unmarked labels under bounded perturbations and small collisions -/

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
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Matching

def Remote (D : Set Velocity) (E : Set Pair) :=
  ∀ v ∉ D, ∀ x w : Velocity, ‖x-v‖ ≤ 2 → (x,w) ∉ E

def mark (D : Set Velocity) : Velocity → ℝ := D.indicator (fun _ => 1)

theorem mark_meas (h : MeasurableSet H₁) : Measurable (mark H₁) :=
  measurable_const.indicator h

theorem mark_nonneg (D : Set Velocity) (v : Velocity) : 0 ≤ mark D v :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem mark_le (D : Set Velocity) (v : Velocity) : mark D v ≤ 1 := by
  by_cases h : v ∈ D <;> simp [mark,h]

theorem Remote.isolated (h : Remote H₁ A₁) (hE : Symmetric A₁) (hR : 1 ≤ R)
    (hv : v ∉ H₁) (ht : ‖V i-v‖ ≤ 1) (hY : ∀ k, ‖Ξ k‖ ≤ 1) :
    Isolated A₁ (V + R⁻¹ • Ξ) i := by
  have hp := zero_lt_one.trans_le hR
  have he : ‖(V + R⁻¹ • Ξ) i-v‖ ≤ 2 := by
    rw [Pi.add_apply,Pi.smul_apply,add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
    have hb := (mul_le_of_le_one_right (inv_pos.mpr hp).le (hY i)).trans
      (inv_le_one_of_one_le₀ hR)
    linarith only [ht,hb]
  intro j
  exact ⟨h v hv _ _ he,fun hy => h v hv _ _ he (hE _ _ hy)⟩

theorem average_gain (hm : MeasurableSet A₁)
    (he : ∀ Y : Configuration n, (∀ k, ‖Y k‖ ≤ 1) →
      c ≤ score A₁ (Ξ+R⁻¹ • Y) - score A₁ (V+R⁻¹ • Y)) :
    c ≤ observable R A₁ Ξ - observable R A₁ V := by
  have hi := smooth_integrable (n := n) (score_meas hm) (score_norm A₁) R
  have hj := tensorDensity_integrable (N := n) SmoothProfile.integrable
  unfold observable smooth
  rw [← integral_sub (hi _) (hi _)]
  refine le_trans (b := ∫ Y : Configuration n, tensorDensity SmoothProfile.kernel Y * c) ?_
    (integral_mono (hj.mul_const c) ((hi _).sub' (hi _)) ?_)
  · rw [integral_mul_const,tensorDensity_mass_one SmoothProfile.mass,one_mul]
  intro Y
  dsimp only
  rw [← mul_sub]
  by_cases h : tensorDensity SmoothProfile.kernel Y = 0
  · rw [h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (he Y (noise_support _ h))
    (tensorDensity_nonneg SmoothProfile.nonneg _)

theorem Remote.monotone (h : Remote H₁ A₁) (hm : MeasurableSet A₁) (hE : Symmetric A₁)
    (hR : 1 ≤ R) (hi : v ∉ H₁) (hj : w ∉ H₁)
    (hi' : ‖V i-v‖ ≤ 1) (hj' : ‖V j-w‖ ≤ 1)
    (he : ∀ k, k ≠ i → k ≠ j → V k = Ξ k) :
    0 ≤ observable R A₁ Ξ - observable R A₁ V := by
  refine average_gain hm fun Y hY => sub_nonneg.mpr ?_
  exact Nat.cast_le.mpr (isolated_mono (h.isolated hE hR hi hi' hY)
    (h.isolated hE hR hj hj' hY) fun k hk hl => by simp [he _ hk hl])

theorem Remote.no_jump (h : Remote H₁ A₁) (hm : MeasurableSet A₁) (hE : Symmetric A₁)
    (hR : 1 ≤ R) (hij : i ≠ j) (hi : V i ∉ H₁) (hj : V j ∉ H₁)
    (hs : ‖shift (extract i j V) σ‖ ≤ 1) :
    jumpDiff i j (observable R A₁) V σ = 0 := by
  have hv (k : Fin n) : ‖collide i j V σ k - V k‖ ≤ 1 := by
    rw [collide_eq_add hij,Pi.add_apply,add_sub_cancel_left]
    exact (norm_le_pi_norm (impulse i j (shift (extract i j V) σ)) k).trans
      ((impulse_norm _ _ _).trans hs)
  apply sub_eq_zero.mpr
  apply le_antisymm
  · exact sub_nonneg.mp (h.monotone hm hE hR hi hj (hv i) (hv j)
      fun _ hk hl => collide_unaffected V σ hk hl)
  exact sub_nonneg.mp (h.monotone hm hE hR hi hj (by simp) (by simp)
    fun _ hk hl => (collide_unaffected V σ hk hl).symm)

end Matching

end FengWangKac.Boltzmann
