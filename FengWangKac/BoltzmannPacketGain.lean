import FengWangKac.BoltzmannPacketTime

/-! # Absorbing finite-population and small-deflection errors in the packet gain -/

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

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}

theorem negligible (hγ : VerySoft γ) (m : ℕ) (C : ℝ) (ha : 2 < a) (hα : 0 < α) :
    ∀ᶠ R : ℝ in atTop, C*R^m*exp (-a*R^2) ≤ α * intensity γ R := by
  filter_upwards [polynomial_absorb (m+3) C (sub_pos.mpr ha) hα,eventually_ge_atTop (1:ℝ)]
    with R h hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (intensity_lower hγ hr) hα.le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [mul_assoc (C*R^(m+3)),← exp_add,pow_add]
  rw [show -(a-2)*R^2 + -2*R^2 = -a*R^2 by ring]
  exact le_of_eq (by ring)

theorem error_budget (hγ : VerySoft γ) (hα : 0 < α) (K B M D : ℝ) :
    ∀ᶠ R in atTop, ∀ t ∈ window R, ∀ d ∈ Icc (0:ℝ) D,
      d/2 * √(4*(K*t)) + M*t + B*R^2*√t ≤ α*intensity γ R := by
  let A := |D|/2 * √(4*K)
  filter_upwards [negligible hγ 2 (A+|M|+|B|) (by norm_num : (2:ℝ) < 6) hα,
    eventually_ge_atTop (1:ℝ)] with R hx hr t ht d hd
  have hp := time_bounds ht
  have hsq : 1 ≤ R^2 := one_le_pow₀ hr
  have hu : t ≤ √t := by
    apply le_sqrt_of_sq_le
    nlinarith [hp.1,hp.2]
  have hv : d/2 * √(4*(K*t)) ≤ A*√t := by
    rw [← mul_assoc,Real.sqrt_mul' _ hp.1.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hd.2.trans (le_abs_self _)) two_pos.le)
        (sqrt_nonneg _)) (sqrt_nonneg _)
  have hm : M*t ≤ |M| * √t :=
    mul_le_mul (le_abs_self _) hu hp.1.le (abs_nonneg _)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_abs_self B) (sq_nonneg R)) (sqrt_nonneg t)
  have ha : 0 ≤ A := by unfold A; positivity
  refine le_trans (add_le_add (add_le_add hv hm) hb) (le_trans ?_ hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (time_root ht) (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ (A+|M|)*√t by positivity)]

theorem gain_lower (hγ : VerySoft γ) (hα : 0 < α) (B C a L D K : ℝ) (b : Angular)
    (f : Velocity → ℝ) :
    ∀ᶠ R in atTop, ∀ t ∈ window R, ∀ P : Pattern R, ∀ d ∈ Icc (0:ℝ) D,
      α*intensity γ R ≤ d*P.inputMass f →
      α/4 * (t*intensity γ R) ≤ P.gain f B C a L b d K t := by
  filter_upwards [error_budget hγ (show 0 < α/4 by positivity) (shortConstant C a L b.betaTwo)
    (smallCost B C a L b) (2*K*rareCost C a L b) D] with R h t ht P d hd hi
  have h₁ := mul_le_mul_of_nonneg_right (h t ht d hd) (time_bounds ht).1.le
  have h₂ := mul_le_mul_of_nonneg_right hi (time_bounds ht).1.le
  unfold Pattern.gain Pattern.largeGain
  linarith only [h₁,h₂]

end Packets

end FengWangKac.Boltzmann
