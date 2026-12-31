import FengWangKac.BoltzmannRestartDeviation
import FengWangKac.BoltzmannTerminalBefore

/-! # The fourth logarithmic power as an admissible restart scale -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

open Partial Partial.Smoothing Viscosity.StrongLimit

/-- The available short-time estimate is for the normalized entropy.
The scale here is for the total entropy. -/
def logSize (n : ℕ) := ⌈(1 + log (n:ℝ))^4⌉₊

theorem logSize_grows : Tendsto logSize atTop atTop := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : 4 ≠ 0) (α := ℝ)).comp
    (tendsto_atTop_mono (fun n => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) ht))

theorem logSize_small : Sublinear logSize := by
  have hl := (log_vanish 1).add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at hl
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hl
  simp only [one_mul,← add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity :
    (0:ℝ) ≤ (1 + log (n:ℝ))^4)).le (by positivity)

theorem initial_budget (h : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hs : 0 ≤ s) (he : Solvable b γ f s) :
    EntropyAt (fun n => particles hf P.base.folded P.soft n s) (version P φ s) logSize := by
  obtain ⟨K,hK,hc⟩ := Continuation.Terminal.finite_before h hf hb P.soft he
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : 0 < n := by omega
  have hs' := right_mem_Icc.mpr hs
  refine ⟨(hc n hn).finite s hs',?_⟩
  rw [totalEntropy_eq hn']
  refine (mul_le_mul_of_nonneg_left ((hc n hn).pointwise s hs') (Nat.cast_nonneg n)).trans ?_
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn').ne']
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hK.le

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
