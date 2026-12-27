import FengWangKac.BoltzmannTiltDeletion

/-! # Comparing a clock step with the regularized pair likelihood -/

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

/-- One-sided logarithmic error of the regularized likelihood.
The error is invariant under a collision of the observed pair. -/
structure Approx (W : Rate) (L : ℝ) (f : Velocity → ℝ) (Q T : Pair → ℝ) (K : ℝ)
    : Prop extends Law f Q where
  clock : Clock W L
  input : Test f
  positive : ∀ p, 0 < Q p
  cost : 0 ≤ K
  cap : ∀ p, 1 + 2*Q p ≤ exp K
  invariant : ∀ p σ, T (outgoing p σ) = T p
  error : ∀ p, log (updated W L f p) - log (Q p) ≤ T p

def compensation (W : Rate) (L : ℝ) (f : Velocity → ℝ) (Q : Pair → ℝ) (τ : ℝ)
    (i j : Fin n) (X : Configuration n) :=
  birth Q τ X i j / updated W L f (extract i j X)

namespace Approx

variable (h : Approx W L f Q T K)
include h

theorem updated_pos (p : Pair) : 0 < updated W L f p :=
  lt_of_lt_of_le (by norm_num) (updated_lower h.clock h.density p)

theorem compensation_pos (hτ : τ ∈ Icc (0:ℝ) (1/2)) (i j : Fin n) (X : Configuration n) :
    0 < compensation W L f Q τ i j X := by
  have ht := sub_pos.mpr (show τ < 1 by linarith [hτ.2])
  exact div_pos (div_pos (mul_pos (h.positive _)
    (h.freePair_bounds hτ.1 X i j).1) (pow_pos ht _)) (h.updated_pos _)

theorem log_compensation (hτ : τ ∈ Icc (0:ℝ) (1/2)) (i j : Fin n) (X : Configuration n) :
    log (remainder Q τ i j X) - correction Q τ X ≤
      T (extract i j X) + log (compensation W L f Q τ i j X) := by
  have hu := h.updated_pos (extract i j X)
  have hq := h.positive (extract i j X)
  have ht := sub_pos.mpr (show τ < 1 by linarith [hτ.2])
  have hd := (h.freePair_bounds hτ.1 X i j).1
  have hs := one_pos.trans_le (h.bulk_lower hτ.1 (Finset.univ \ ends (i,j)) X)
  have hb := one_pos.trans_le (h.bulk_lower hτ.1 Finset.univ X)
  change _ ≤ _ + log ((Q (extract i j X) * freePair Q τ X i j / (1-τ)^2) / _)
  rw [log_div (by positivity) hu.ne',log_div (by positivity) (by positivity),
    log_mul hq.ne' hd.ne',freePair,log_div hs.ne' hb.ne',log_pow,remainder,correction]
  push_cast
  have hl := log_nonpos ht.le (sub_le_self _ hτ.1)
  linarith only [hl,h.error (extract i j X)]

theorem local_test (hτ : τ ∈ Icc (0:ℝ) (1/2)) (hij : i ≠ j)
    (X Y : Configuration n) (hz : remainder Q τ i j Y = remainder Q τ i j X)
    (ht : T (extract i j Y) = T (extract i j X)) :
    correction Q τ X - correction Q τ Y ≤
      expense Q T τ K i j X + log (compensation W L f Q τ i j Y) := by
  have h₁ := h.log_compensation hτ i j Y
  rw [hz,ht] at h₁
  unfold expense
  linarith only [h₁,h.delete_le hτ.1 hτ.2 h.cost h.cap hij X]

theorem jump_test (hτ : τ ∈ Icc (0:ℝ) (1/2)) (hij : i ≠ j) (z : Attempt n) :
    correction Q τ z.1 - correction Q τ ((W.particle hij).target z) ≤
      expense Q T τ K i j z.1 + log (compensation W L f Q τ i j ((W.particle hij).target z)) := by
  rw [Rate.particle_target,nextState]
  apply h.local_test hτ hij _ _ (remainder_collide _ _ _ _ _ _)
  rw [extract_collide hij,h.invariant]

end Approx

end Tilt

end Matching

end FengWangKac.Boltzmann
