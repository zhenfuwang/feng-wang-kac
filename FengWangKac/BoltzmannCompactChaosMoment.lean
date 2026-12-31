import FengWangKac.BoltzmannTerminalAlternative
import FengWangKac.BoltzmannHSExStopped

/-! # A common exponential moment for viscosity approximations and their limits -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.CompactChaos
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix

open Exponential

theorem penalty_bound (P : Scheme b γ f) (B K : ℝ) :
    ∃ D > (0:ℝ), ∀ n, penalty (P.law n) (exponent γ n) B K ≤ D := by
  let U := (∫ z, localPower γ z) + |2*K + 1 + B|
  have hu : 0 ≤ U := add_nonneg (integral_nonneg (localPower_nonneg _)) (abs_nonneg _)
  have hv := add_pos b.second_pos P.extra.second_pos
  refine ⟨1+(b.betaTwo + P.extra.betaTwo)*U,by positivity,fun n =>
    add_le_add le_rfl (mul_le_mul (P.angle_bound n) ?_ (abs_nonneg _) hv.le)⟩
  have he := Viscosity.radial_mono P.soft (P.kinetic n) (exponent_range P.below n).1.le
  unfold Relaxation.radialCost U
  rw [show 2*K + ((∫ z, localPower (exponent γ n) z) + 1 + B) =
    (∫ z, localPower (exponent γ n) z) + (2*K + 1 + B) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rwa [abs_of_nonneg (integral_nonneg (localPower_nonneg _))]

theorem moments (P : Scheme b γ f) (hf : Datum f C a L) (hT : 0 ≤ T) :
    ∃ α > (0:ℝ), ∃ K > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T,
      Expected volume (fun v => exp (α*‖v‖^2) * P.path n t v) K := by
  obtain ⟨K,hK,h₀⟩ := Exponential.initial hf
  obtain ⟨D,hD,hd⟩ := penalty_bound P (Fisher.cubicCap f) K
  have hα := half_pos hf.decay
  refine ⟨cooling (a/2) D T,cooling_pos hα hD hT,K,hK,fun n t ht => ?_⟩
  obtain ⟨_,_,_,_,hb,_⟩ := P.angular n
  obtain ⟨_,_,_,_,_,hu⟩ := P.regular n T hT
  let R := penalty (P.law n) (exponent γ n) (Fisher.cubicCap f) K
  have hr : 0 < R := penalty_pos _ _ _ _
  have he : cooling (a/2) D T ≤ cooling (a/2) R t := by
    refine le_trans ?_ (cooling_antitone hα hr ht.1 ht.2)
    exact div_le_div_of_nonneg_left hα.le (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hd n) hα.le) hT))
  have hl (j : ℕ) := truncated hu hb (P.kinetic n) (P.gap n) (Scheme.square γ n)
    hα (by rwa [P.initial]) j _ ht
  simp only [P.initial] at hl
  have hh := Exponential.limit (hu.slice _ ht) (cooling_pos hα hr ht.1) hK hl
  have hm := (hu.slice _ ht).continuous.measurable
  have hv := (hu.slice _ ht).density.pos
  refine hh.mono (by fun_prop) (fun v => (mul_pos (exp_pos _) (hv v)).le) (fun v => ?_)
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul he
    (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) (cooling_pos hα hr ht.1).le)) (hv v).le

theorem exponential (hP : P.Limit φ u) (hf : Datum f C a L) (hT : 0 ≤ T) :
    ∃ α > (0:ℝ), ∃ K > (0:ℝ), ∀ t ∈ Icc 0 T,
      Expected volume (fun v => exp (α*‖v‖^2) * u t v) K := by
  obtain ⟨α,hα,K,hK,hh⟩ := moments P hf hT
  refine ⟨α,hα,K,hK,fun t ht => expected_limit (fun n => hh (φ n) t ht)
    (fun n v => (mul_pos (exp_pos _) ((P.positive (φ n) ht.1).pos v)).le) ?_⟩
  exact (hP.pointwise _ ht.1).mono fun v hv => hv.const_mul _

end Continuation.CompactChaos
end FengWangKac.Boltzmann
