import FengWangKac.BoltzmannTiltForward

/-! # The integrated error of the matching reference against the retained forward step -/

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

def forwardCost (n : ℕ) (B t d : ℝ) := speed n B*t*d + (speed n B - B)*t*2

theorem forward_distance (hw : Clock W B) (ht : Test f) (hq : Law f Q) (hn : 2 ≤ n)
    (hs : 0 ≤ t)
    (he : (∫ x, |rowDensity f Q x-rowDensity f (updated W B f) x|) ≤ d) :
    (∫ x, |mixture f Q (speed n B*t) x - forward W f t x|) ≤ forwardCost n B t d := by
  have hf := hq.density
  have hi := row_integrable hf (pairDensity_integrable hf hq.test)
  have hj := (update_row_int hw hf ht).1
  have hu := (hi.sub' hj).abs
  have hv := (hj.sub' hf.integrable).abs
  have ha := mul_nonneg (speed_bound hn hw.positive.le).1 hs
  have hb := mul_nonneg (sub_nonneg.mpr (clock_speed_gap hn hw.positive.le).1) hs
  have hm : Integrable (mixture f Q (speed n B*t)) := by
    simp_rw [show mixture f Q (speed n B*t) = (fun x => f x +
      speed n B*t*(rowDensity f Q x-f x)) from funext (mixture_eq _ _ _)]
    exact hf.integrable.add'' ((hi.sub' hf.integrable).const_mul _)
  have hk := hu.const_mul (speed n B*t)
  have hl := hv.const_mul ((speed n B-B)*t)
  refine (integral_mono_ae ((hm.sub' (forward_integrable hw hf t)).abs)
    (hk.add'' hl) ?_).trans ?_
  · filter_upwards [forward_eq hw hf ht t] with x hx
    rw [mixture_eq,hx]
    have eq (x y z : ℝ) :
        x + speed n B*t*(y-x) - (x+B*t*(z-x)) =
          speed n B*t*(y-z) + (speed n B-B)*t*(z-x) := by ring
    rw [eq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul,abs_of_nonneg ha,abs_mul,abs_of_nonneg hb]
  rw [integral_add hk hl,integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he ha)
    (mul_le_mul_of_nonneg_left (update_row_gap hw hf ht) hb)

theorem power_forward (hn : Large n) (hb : 0 ≤ B) (hh : PowerBound n (2*B) 1)
    (ht : PowerBound n t (-800)) :
    PowerBound n (forwardCost n B t (scalePow n (-187))) (-985) := by
  have hs := speed_bound hn.population hb
  have hv := clock_speed_gap hn.population hb
  have hp := hh.lower hs.1 hs.2.1
  have hq := (hh.mul hn.reciprocal).lower (sub_nonneg.mpr hv.1) hv.2
  exact (((hp.mul ht).mul (power_self n (-187))).sum ((hq.mul ht).mul hn.two) hn).mono hn
    (by norm_num)

theorem mixture_distance (hw : Clock W B) (ht : Test f) (hq : Law f Q) (hn : Large n)
    (hh : PowerBound n (2*B) 1) (hs : PowerBound n t (-800))
    (he : (∫ x, |rowDensity f Q x-rowDensity f (updated W B f) x|) ≤ scalePow n (-187)) :
    (∫ x, |mixture f Q (speed n B*t) x - forward W f t x|) ≤ scalePow n (-985) :=
  (forward_distance hw ht hq hn.population hs.nonneg he).trans
    (power_forward hn hw.positive.le hh hs).le

end Tilt

end Matching

end FengWangKac.Boltzmann
