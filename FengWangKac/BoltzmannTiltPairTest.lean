import FengWangKac.BoltzmannJumpScore
import FengWangKac.BoltzmannTiltTests
import FengWangKac.BoltzmannEmpirical
import FengWangKac.BoltzmannMaster

/-! # Entropy comparison for one bounded collision of the observed pair -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}

namespace Approx

variable (h : Approx W L f Q T K)
include h

theorem expense_integrable (hi : Integrable F) (ht : 0 ≤ τ) (i j : Fin n)
    (he : Integrable (fun X => F X * T (extract i j X))) :
    Integrable (fun X => F X * (expense Q T τ K i j X - 1)) := by
  have ht' := (Test.const (2*(1+2*K))).mul ((h.chance_test ht i).add (h.chance_test ht j))
  simp only [expense,mul_sub,mul_add (F _),mul_one]
  exact ((weighted_test hi ht').add he).sub hi

theorem compensation_eq (τ : ℝ) (i j : Fin n) (X : Configuration n) :
    compensation W L f Q τ i j X * updated W L f (extract i j X) = birth Q τ X i j :=
  div_mul_cancel₀ _ (h.updated_pos _).ne'

theorem pair_test (hτ : τ ∈ Icc (0:ℝ) (1/2)) (hij : i ≠ j)
    (hi : Integrable F) (hf : ∀ᵐ X ∂volume, 0 ≤ F X)
    (hc : (W.particle hij).FiniteTerms F (tensorDensity f))
    (he : Integrable (fun X => F X * T (extract i j X))) :
    logPair W F (tensorDensity f) i j - expectation F (Boltzmann.step W i j (correction Q τ)) ≤
      L * (∫ X, F X * birth Q τ X i j + F X * (expense Q T τ K i j X - 1)) := by
  have ha := particle_update h.clock h.density h.input hij
  have hb := h.correction_test n hτ.1
  have hm (X : Configuration n) :
      0 ≤ expense Q T τ K i j X + log (compensation W L f Q τ i j X) := by
    simpa only [sub_self] using h.local_test hτ hij X X rfl rfl
  have hg := weighted_test hi (h.compensation_test hτ.1 i j)
  have hk : Integrable (fun X => F X * compensation W L f Q τ i j X *
      updated W L f (extract i j X)) := by
    simp_rw [mul_assoc,h.compensation_eq]
    exact weighted_test hi (h.birth_test hτ.1 i j)
  have hu := ha.comparison hf hc.support (h.compensation_pos hτ i j) hm (h.jump_test hτ hij)
    (hc.corrected ha.bounded hi hf ha.pos hb) hg hk (h.expense_integrable hi hτ.1 i j he)
  rw [hc.corrected_integral ha.bounded hi hf ha.pos hb] at hu
  simp_rw [h.compensation_eq] at hu
  rw [logPair_eq W _ _ hij,step_eq W hij]
  exact hu

end Approx

end Tilt

end Matching

end FengWangKac.Boltzmann
