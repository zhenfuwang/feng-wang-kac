import FengWangKac.BoltzmannTiltRetainedGap

/-! # A relative error plus a Gaussian error for the instantaneous collision drift -/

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
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

def evolutionPrice (b : Angular) (L C a R : ℝ) :=
  (relativePrice b L C R + 4*rateClock b*C*weightMass (a/8)) * fluxPrice b L C a

theorem rateClock_pos (b : Angular) : 0 < rateClock b := by
  have h := angleMoment_nonneg b 2
  unfold rateClock speedup capFrequency
  positivity

theorem evolutionPrice_nonneg (b : Angular) (hl : 0 ≤ L) (hc : 0 ≤ C) (ha : 0 < a) (R : ℝ) :
    0 ≤ evolutionPrice b L C a R :=
  mul_nonneg (add_nonneg (relativePrice_nonneg _ hl hc _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rateClock_pos b).le) hc)
      (weightMass_nonneg _))) (fluxPrice_nonneg _ hl _ ha)

theorem collision_gap (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hu : LogSolution b₀ γ u₀ T₀ c C a A L)
    (hs : s ∈ Icc (0:ℝ) T₀) (ht : s ≤ t) (R : ℝ) (x : Velocity) :
    |softQ b₀ γ (u₀ s) x - Boltzmann.Q (retained b₀ γ) (u₀ 0) (u₀ 0) x| ≤
      relativePrice b₀ L C R * u₀ 0 x +
        (evolutionPrice b₀ L C a R*t + fluxPrice b₀ L C a * farScale a R) * weight (a/8) x := by
  have hh := solution_gap hb.folded hγ hu hs
  have hf := hu.initial
  have hg := hu.slice s hs
  have hd := retained_remainder hb hγ hg R x
  have hw := retained_clock hb hγ
  have hv := hh.operator hg hf hb.folded hγ hw.bounded (retained_axial _ γ) (retained_le _ _) x
  have hl := hf.logControl.nonneg
  have hc := hf.bounds.upper_pos.le
  have ha := hf.bounds.decay
  have hp := relativePrice_nonneg b₀ hl hc R
  have hi := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hh x)) hp
  have hj := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (evolutionPrice_nonneg b₀ hl hc ha R) (weight_pos (a/8) x).le)
  refine (abs_sub_le _ _ _).trans ((add_le_add hd hv).trans ?_)
  unfold evolutionPrice at hj ⊢
  linarith only [hi,hj]

end Tilt

end Matching

end FengWangKac.Boltzmann
