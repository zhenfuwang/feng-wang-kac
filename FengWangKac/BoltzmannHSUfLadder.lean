import FengWangKac.BoltzmannHSUfIterate

/-! # A geometric sequence of Hölder exponents reaches the next order -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

theorem Strong.step (h : Strong u T (d+2) α)
    (hu : LogSolution b γ u T c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ μ, Strong u T (d+1+2) μ := by
  obtain ⟨r,hr,hr'⟩ := exists_between
    (lt_add_of_pos_right (1:ℝ) (stepSize_pos hb.exponent.1 (d+2)))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/α) hr
  have hi := (div_lt_iff₀ h.exponent.1).mp hn
  clear hn
  induction n generalizing α with
  | zero =>
    rw [pow_zero,one_mul] at hi
    exact (lt_asymm hi h.exponent.2).elim
  | succ n ih =>
    by_cases he : 1 < improved (d+2) ν₀ α
    · exact h.successor hu hγ hb he
    have hh : r*α < improved (d+2) ν₀ α :=
      mul_lt_mul_of_pos_right hr' h.exponent.1
    have hm : r*α ∈ Ioo (0:ℝ) 1 :=
      ⟨mul_pos (zero_lt_one.trans hr) h.exponent.1,hh.trans_le (le_of_not_gt he)⟩
    rw [pow_succ,mul_assoc] at hi
    exact ih (h.increase hu hγ hb hm hh) hi

theorem Strong.higher (h : Strong u T 2 α)
    (hu : LogSolution b γ u T c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) (n : ℕ) :
    ∃ μ, Strong u T (n+2) μ := by
  induction n with
  | zero => exact ⟨α,h⟩
  | succ n ih =>
    obtain ⟨_,hi⟩ := ih
    exact hi.step hu hγ hb

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
