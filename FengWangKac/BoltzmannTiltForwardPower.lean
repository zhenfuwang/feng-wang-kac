import FengWangKac.BoltzmannTiltForwardRemainder

/-! # Closing the reference estimate uniformly on the shrinking interval -/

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

theorem power_far (hn : Large n) (ha : 0 < a) :
    PowerBound n (farScale a (logRadius (a/2) n)) (-960) := by
  have hh := logRadius_tail (half_pos ha) hn.one
  rw [show a/2/4 = a/8 by ring] at hh
  exact hn.reciprocal.lower (farScale_pos _ _).le hh

theorem power_drift (hn : Large n) (ha : 0 < a)
    (he : PowerBound n (evolutionPrice b₀ L C a (logRadius (a/2) n)) 1)
    (hf : PowerBound n (fluxPrice b₀ L C a) 1)
    (hw : PowerBound n (weightMass (a/8)) 1) (ht : PowerBound n t (-800)) :
    PowerBound n (driftError b₀ L C a (logRadius (a/2) n) t * weightMass (a/8)) (-985) := by
  have hh := (he.mul ht).sum (hf.mul (power_far hn ha)) hn
  exact ((hh.mul ht).mul hw).mono hn (by norm_num)

theorem evolution_subpower (b : Angular) (hl : 0 ≤ L) (hc : 0 ≤ C) (ha : 0 < a) :
    Subpower (fun n => evolutionPrice b L C a (logRadius (a/2) n)) := by
  have hp := projection_subpower b hl hc (half_pos ha)
  have hh := Subpower.constant (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (rateClock_pos b).le) hc)
    (weightMass_nonneg (a/8)))
  exact (hp.add hh).mul (Subpower.constant (fluxPrice_nonneg _ hl _ ha))

theorem forward_control (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hu : LogSolution b₀ γ u₀ T₀ c C a A L) :
    ForwardControl (retained b₀ γ) (u₀ 0) u₀ T₀ := by
  have hf := hu.initial
  have ha := hf.bounds.decay
  have hc := hf.bounds.upper_pos.le
  have hl := hf.logControl.nonneg
  filter_upwards [eventually_large,power_constant (rateClock_pos b₀).le,
    power_constant (fluxPrice_nonneg b₀ hl C ha),power_constant (weightMass_nonneg (a/8)),
    projection_subpower b₀ hl hc (half_pos ha) 1 one_pos,
    evolution_subpower b₀ hl hc ha 1 one_pos] with n hn hB hp hw hr he
  intro t ht
  have hv := hn.power_time (in_window ht)
  refine forward_reference hb hγ hu (in_time ht)
    ((hB.mul hv).at_most_half hn (by norm_num)) (logRadius (a/2) n) ?_
    (power_drift hn ha he hp hw hv).le
  exact (((hn.two.mul hr).mul hv).mono hn (by norm_num : (1:ℝ)+1+ -800 ≤ -770)).le

end Tilt

end Matching

end FengWangKac.Boltzmann
