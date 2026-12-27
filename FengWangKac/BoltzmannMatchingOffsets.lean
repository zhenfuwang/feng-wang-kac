import FengWangKac.BoltzmannMatchingKernel
import FengWangKac.BoltzmannTensor

/-! # Translated smoothing densities with a common pairwise volume bound -/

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

def others (h : i ≠ j) (V : Configuration n) :=
  remaining SmoothProfile.kernel (separate h V).2

theorem others_nonneg (h : i ≠ j) (V : Configuration n) : 0 ≤ others h V :=
  Finset.prod_nonneg (s := Finset.univ) fun k _ => SmoothProfile.nonneg ((separate h V).2 k)

def offset (i j : Fin n) (z : Velocity) (V : Configuration n) :=
  tensorDensity SmoothProfile.kernel (V + impulse i j z)

def capOn (h : i ≠ j) (z : Velocity) (V : Configuration n) :=
  unitCap (extract i j V + tangent z) * others h V

theorem offset_eq (h : i ≠ j) (z : Velocity) (V : Configuration n) :
    offset i j z V = kernelPair (extract i j V + tangent z) * others h V := by
  have hx : extract i j (V + impulse i j z) = extract i j V + tangent z := by
    simp [extract,impulse,h.symm,tangent]
  have hy : (separate h (V + impulse i j z)).2 = (separate h V).2 := by
    funext k
    have hk := not_or.mp k.property
    simp [separate_snd,impulse,hk.1,hk.2]
  rw [offset,split_product h,hx,hy]
  rfl

theorem offset_integrable (i j : Fin n) (z : Velocity) :
    Integrable (offset i j z) :=
  (measurePreserving_add_right volume (impulse i j z)).integrable_comp_of_integrable
    (tensorDensity_integrable SmoothProfile.integrable)

theorem capOn_nonneg (h : i ≠ j) (z : Velocity) (V : Configuration n) :
    0 ≤ capOn h z V := mul_nonneg (cap_nonneg _) (others_nonneg _ _)

theorem tangent_preserving (z : Velocity) :
    MeasurePreserving (fun p => p + tangent z) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right volume z).prod (measurePreserving_add_right volume (-z))

theorem capOn_integrable (h : i ≠ j) (z : Velocity) : Integrable (capOn h z) := by
  have hi : Integrable (fun p => unitCap (p + tangent z)) :=
    (tangent_preserving z).integrable_comp_of_integrable cap_integrable
  have hj : Integrable (remaining (i := i) (j := j) SmoothProfile.kernel) :=
    Integrable.of_integral_ne_zero ((integral_remaining i j SmoothProfile.mass).trans_ne one_ne_zero)
  exact (separate_preserving h).integrable_comp_of_integrable (hi.mul_prod hj)

theorem capOn_mass (h : i ≠ j) (z : Velocity) : (∫ V, capOn h z V) = capMass := by
  have he := integrate_pair h SmoothProfile.mass (fun p => unitCap (p+tangent z))
  exact he.trans (Sums.pull_integral (tangent_preserving z) cap_integrable)

theorem offset_gap (hc : TestBound kernelPair C) (h : i ≠ j)
    (v w : Velocity) (V : Configuration n) :
    |offset i j v V - offset i j w V| ≤
      C*‖v-w‖ * (capOn h v V + capOn h w V) := by
  have hh := hc.first_difference (extract i j V+tangent v) (extract i j V+tangent w)
  rw [tangent_diff,Real.norm_eq_abs] at hh
  have hp := others_nonneg h V
  have hC := hc.nonneg
  rw [offset_eq h,offset_eq h,← sub_mul,abs_mul,abs_of_nonneg hp,capOn,capOn,← add_mul,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp
  by_cases h₁ : kernelPair (extract i j V+tangent v) = 0
  · by_cases h₂ : kernelPair (extract i j V+tangent w) = 0
    · rw [h₁,h₂,sub_zero,abs_zero]
      exact mul_nonneg (by positivity) (add_nonneg (cap_nonneg _) (cap_nonneg _))
    rw [cap_one h₂]
    exact hh.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (cap_nonneg _)))
  rw [cap_one h₁]
  exact hh.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (cap_nonneg _)))

end Matching

end FengWangKac.Boltzmann
