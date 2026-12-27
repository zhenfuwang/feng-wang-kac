import FengWangKac.BoltzmannMatchingSplit
import FengWangKac.BoltzmannMatchingSmall

/-! # Matching patterns and the time-integrated gain from large collisions -/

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

structure Pattern (R : ℝ) where
  marked : Set Velocity
  first : Set Velocity
  second : Set Velocity
  edge : Set Pair
  enlarged : Set Pair
  scale : 1 ≤ R
  markedMeas : MeasurableSet marked
  firstMeas : MeasurableSet first
  secondMeas : MeasurableSet second
  edgeMeas : MeasurableSet edge
  enlargedMeas : MeasurableSet enlarged
  symmetric : Symmetric edge
  remote : Remote marked edge
  enlarge : ∀ x y a b : Velocity, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      (x + R⁻¹ • a,y + R⁻¹ • b) ∈ edge → (x,y) ∈ enlarged

namespace Pattern

variable (P : Pattern R)

def test (V : Configuration n) := observable R P.edge V

def inputMass (f : Velocity → ℝ) :=
  (∫ v in P.first, f v)*(∫ w in P.second, f w)

def largeGain (f : Velocity → ℝ) (C a L : ℝ) (b : Angular) (d D t : ℝ) :=
  d/2 * (P.inputMass f - √(4*(shortConstant C a L b.betaTwo * t))) -
    2*D*(rareCost C a L b*t)

theorem test_nonneg (V : Configuration n) : 0 ≤ P.test V :=
  (observable_bounds P.edgeMeas R V).1

theorem test_bound (V : Configuration n) : ‖P.test V‖ ≤ (n:ℝ)/2 :=
  observable_norm P.edgeMeas R V

theorem test_meas : Measurable (P.test (n := n)) := observable_meas P.edgeMeas R

theorem large_drift (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hγ : VerySoft γ) (hb : b.Folded) (he : ∀ z, W z ≤ full b γ z)
    (hw' : W'.pair.Bounded D) (hc : Creates W' P.marked P.first P.second P.edge R d₀)
    (ht : t ∈ Icc 0 1) (hm : (∫ v in P.marked, f v) ≤ t) :
    P.largeGain f C a L b d₀ D t * t ≤
      drift (fun r => hf.datum.boundedFlow hn hw r) W' P.test t := by
  let G := P.largeGain f C a L b d₀ D t
  have hi := hf.datum.master_time hn hw hw' ht.1 (P.test_meas (n := n)).aestronglyMeasurable
    P.test_bound
  rw [drift,← intervalIntegral.integral_const_mul]
  refine le_trans (b := ∫ _ in (0:ℝ)..t, G) ?_
    (intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const (hi.const_mul _) ?_)
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
  intro s hs
  have hx := hf.datum.bounded_law hn hw hs.1
  have hu := hc.expected_master hw' P.remote P.edgeMeas P.symmetric P.scale P.markedMeas
    P.firstMeas P.secondMeas hf.density hx.symmetric (hx.entropy_pair hf.density hf.bounds) hn
  refine le_trans ?_ hu
  have hp : 0 ≤ shortConstant C a L b.betaTwo := by
    have := b.second_pos
    have := linearMoment_nonneg hf.bounds.upper_pos.le a
    unfold shortConstant shortMomentBound
    positivity
  have hh := (hf.short_initial hn hw hγ hb he
    (show s ∈ Icc 0 1 from ⟨hs.1,hs.2.trans ht.2⟩)).trans (mul_le_mul_of_nonneg_left hs.2 hp)
  have hl := rare_short hf hn hw hγ hb he P.markedMeas ht hs hm
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh (by norm_num)))) (div_nonneg hc.positive two_pos.le))
      (mul_le_mul_of_nonneg_left hl (mul_nonneg two_pos.le hw'.nonneg))

end Pattern
end Matching

end FengWangKac.Boltzmann
