import FengWangKac.BoltzmannTiltLogMotion
import FengWangKac.BoltzmannMatchingCarre

/-! # Small changes of the matching logarithm in the carré du champ -/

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
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}

def SmallMotion (Q : Pair → ℝ) (C : ℝ) :=
  ∀ p σ, ‖shift p σ‖ ≤ 1 →
    Motion Q p (outgoing p σ) (C * min (Boltzmann.speed p) 1 * ‖shift p σ‖)

def logCost (K C : ℝ) := 2*(2*(1+2*K))*C

theorem angular_square (hb : b₀.Folded) (hw : ∀ z, W z ≤ full b₀ γ z)
    {g : Direction → ℝ} (h : ∀ σ, W (p₀,σ) ≠ 0 → |g σ| ≤ B*‖shift p₀ σ‖) :
    (∫ σ, W (p₀,σ)*(g σ)^2 ∂surface) ≤
      B^2 * radialFactor γ (Boltzmann.speed p₀) * b₀.betaTwo := by
  have he (σ : Direction) (hh : W (p₀,σ) ≠ 0) :
      |(g σ)^2| ≤ B^2 * Boltzmann.speed p₀^2 * (1-dot (incoming p₀) σ) := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (h σ hh) 2
    rw [sq_abs,mul_pow,shift_square] at hu
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [hu,sq_nonneg (g σ)]
  exact (le_abs_self _).trans ((angularEnergy_control hb hw he).trans
    ((mul_le_mul_of_nonneg_left (angularEnergy_le hb hw p₀) (sq_nonneg B)).trans_eq
      (mul_assoc _ _ _).symm))

namespace Law

variable (h : Law f Q)
include h

theorem step_carre (hτ : τ ∈ Icc (0:ℝ) (1/2)) (hij : i ≠ j)
    (hk : 0 ≤ K) (hq : ∀ p, 1+2*Q p ≤ exp K) (hc : 0 ≤ C) (hm : SmallMotion Q C)
    (hγ : VerySoft γ) (hb : b₀.Folded) (hw : ∀ z, W z ≤ full b₀ γ z)
    (hs : SmallChanges W) (X : Configuration n) :
    carreStep W i j (correction Q τ) X ≤
      2 * logCost K C ^ 2 * b₀.betaTwo * (chance Q τ X i + chance Q τ X j) := by
  let p := extract i j X
  let m := chance Q τ X i + chance Q τ X j
  have hr := speed_nonneg p
  have he (σ : Direction) (he : W (p,σ) ≠ 0) :
      |jumpDiff i j (correction Q τ) X σ| ≤
        logCost K C * m * min (Boltzmann.speed p) 1 * ‖shift p σ‖ := by
    have hh := hm p σ ((shift_le_deflection p σ).trans (hs _ he))
    refine (h.log_jump hτ hij hk hq X (by positivity) hh).trans_eq ?_
    unfold logCost m
    ring
  refine (angular_square hb hw he).trans ?_
  have h₁ : m^2 ≤ 2*m := by
    obtain ⟨hi,hi'⟩ := h.chance_bounds hτ.1 X i
    obtain ⟨hj,hj'⟩ := h.chance_bounds hτ.1 X j
    unfold m
    nlinarith
  have ht := mul_le_mul_of_nonneg_left (radial_min hγ hr) (sq_nonneg m)
  have hu := mul_le_mul_of_nonneg_left ((ht.trans (by simpa using h₁))) (sq_nonneg (logCost K C))
  have hv := mul_le_mul_of_nonneg_right hu b₀.second_pos.le
  unfold m at hv
  linarith only [hv]

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
