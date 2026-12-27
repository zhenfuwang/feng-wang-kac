import FengWangKac.BoltzmannMatchingShift
import FengWangKac.BoltzmannShortLog

/-! # Two uniform estimates on the matching score along a collision -/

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

theorem smooth_deficit_gap (hc : TestBound kernelPair C) (hR : 1 ≤ R)
    (hm : MeasurableSet A₁) (hE : Symmetric A₁)
    (h : i ≠ j) (V : Configuration n) (z : Velocity)
    (hz : ‖z‖ ≤ speed (extract i j V)) :
    |smooth R (deficit i j A₁) (V+impulse i j z) - smooth R (deficit i j A₁) V| ≤
      8*capMass*C*R^2 * min (speed (extract i j V)) 1 * ‖z‖ := by
  let H := fun Y => deficit i j A₁ (V+R⁻¹ • Y)
  let T := kernelAverage i j H
  let w := V j - V i
  let a := (-R) • z
  let b := (-R) • (w-z)
  have hp := zero_lt_one.trans_le hR
  have h₁ : Measurable H := (deficit_meas hm _ _).comp (by fun_prop)
  have h₂ (Y) : ‖H Y‖ ≤ 2 :=
    (Real.norm_of_nonneg (deficit_bounds _ _ _ _).1).le.trans (deficit_bounds _ _ _ _).2
  have hu : T a = T b := average_deficit_symm hp hE h V z
  have hv : T 0 = T (b+a) := by
    have hs := average_deficit_symm hp hE h V 0
    have he : b+a = (-R) • w := by rw [show b+a = (-R) • ((w-z)+z) from (smul_add _ _ _).symm,
      sub_add_cancel]
    rw [he]
    simpa only [smul_zero,sub_zero] using hs
  have h₀ : smooth R (deficit i j A₁) V = T 0 := by
    have he := smooth_impulse hp (deficit i j A₁) V i j 0
    simpa only [smul_zero,show impulse i j 0 = 0 by funext k; simp [impulse],add_zero] using he
  rw [smooth_impulse hp,h₀]
  change |T a - T 0| ≤ _
  have ha : ‖a‖ = R*‖z‖ := by unfold a; rw [norm_smul,norm_neg,Real.norm_of_nonneg hp.le]
  have hw : ‖w‖ = speed (extract i j V) := norm_sub_rev _ _
  have hC := hc.nonneg
  have hM := capMass_nonneg
  rcases le_total (speed (extract i j V)) 1 with hs|hs
  · rw [min_eq_left hs]
    have hb : ‖b‖ ≤ R*(2*speed (extract i j V)) := by
      unfold b
      rw [norm_smul,norm_neg,Real.norm_of_nonneg hp.le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [hw,two_mul]; gcongr)) hp.le
    have he := average_second hc h h₁ h₂ 0 b a
    change |(T (0+a)-T 0)-(T (b+a)-T b)| ≤ _ at he
    rw [zero_add,← hu,← hv,zero_sub,norm_neg,ha,show T a-T 0-(T 0-T a) = 2*(T a-T 0) by ring,
      abs_mul,abs_of_pos two_pos] at he
    have he' := he.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    linarith only [he']
  rw [min_eq_right hs]
  have he := average_first hc h h₁ h₂ a 0
  rw [sub_zero,ha] at he
  refine he.trans ?_
  have hr : R ≤ R^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ 4*capMass*C*‖z‖ by positivity),
    show 0 ≤ 4*capMass*C*R^2*‖z‖ by positivity]

theorem jump (hc : TestBound kernelPair C) (hR : 1 ≤ R)
    (hm : MeasurableSet A₁) (hE : Symmetric A₁)
    (h : i ≠ j) (V : Configuration n) (σ : Direction) :
    |jumpDiff i j (observable R A₁) V σ| ≤
      8*capMass*C*R^2 * min (speed (extract i j V)) 1 * ‖shift (extract i j V) σ‖ := by
  rw [jumpDiff,observable_increment hm (fun _ hi hj => collide_unaffected V σ hi hj),
    collide_eq_add h]
  exact smooth_deficit_gap hc hR hm hE h V _ (shift_le_speed _ _)

end Matching

end FengWangKac.Boltzmann
