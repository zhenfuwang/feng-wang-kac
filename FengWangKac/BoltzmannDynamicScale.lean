import FengWangKac.BoltzmannDynamicCutLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A growing coefficient in the integrated production test -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Dynamic
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J J' : ℝ → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}

def cubic (a : ℝ) (n : ℕ) := a * log n ^ 3

theorem cubic_top (ha : 0 < a) : Tendsto (cubic a) atTop atTop :=
  ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp log_population).const_mul_atTop ha

theorem cubic_small (a : ℝ) : Tendsto
    (fun n : ℕ => cubic a n * (n:ℝ)^((-5:ℝ)/6)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ)
    (by norm_num : (0:ℝ) < 5/6)).tendsto_div_nhds_zero
  have he := (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul a
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  change a * (log n ^ (3:ℝ) / (n:ℝ)^((5:ℝ)/6)) = cubic a n * (n:ℝ)^((-5:ℝ)/6)
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,cubic,
    neg_div,Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv,mul_assoc]

theorem short_scales (ha : 0 < a) (hB : 0 ≤ B) (K : ℝ) :
    ∀ᶠ n in atTop, 0 ≤ cubic (a/4) n ∧
      2*(3+cubic (a/4) n) + K < cubic a n ∧
      ∀ t ≤ (n:ℝ)^((-5:ℝ)/6), (B+cubic (a/4) n)*t ≤ 1/2 := by
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^((-5:ℝ)/6)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/6)).comp
      tendsto_natCast_atTop_atTop |>.congr' (Eventually.of_forall fun _ => by simp [neg_div])
  have hh := (hp.const_mul B).add (cubic_small (a/4))
  rw [mul_zero,zero_add] at hh
  have ht := cubic_top (show 0 < a/4 by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop 0),
    ht.eventually (eventually_gt_atTop (6+K)),hh.eventually
    (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn ho he
  refine ⟨hn,?_,fun t h => (mul_le_mul_of_nonneg_left h (add_nonneg hB hn)).trans ?_⟩
  · unfold cubic at *
    linarith only [hn,ho]
  rw [add_mul]
  exact he

end Packets.Dynamic

end FengWangKac.Boltzmann
