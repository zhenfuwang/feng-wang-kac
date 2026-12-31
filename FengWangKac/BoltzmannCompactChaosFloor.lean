import FengWangKac.BoltzmannCompactChaosSpread

/-! # One Gaussian lower bound for all approximation indices and all times -/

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

open Spread Decay
variable {η : ℝ} {j : ℕ}

theorem late_floor (P : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ s ≥ 1, ∃ c C, ∀ n t, s ≤ t → Floor (P.path n t) c C := by
  obtain ⟨s,hs,m,hm,hf⟩ := seed P hb
  obtain ⟨K,hK,hstep⟩ := expansion P hb
  obtain ⟨C,hC,h⟩ := height_lower hK hm
  have hi (n j : ℕ) : BallBound (P.path n) (start s j) (Spread.radius j) (height K m j) := by
    induction j with
    | zero =>
      rw [show start s 0 = s by unfold start width; norm_num]
      exact hf n
    | succ j ih =>
      rw [start_succ]
      exact hstep n (start_mem hs j).1 (radius_one j) (height_mem hK hm j) (width_mem j) ih
  refine ⟨s+1/16,by linarith,exp (-C),8*C,fun n t ht => ⟨by positivity,by positivity,fun v => ?_⟩⟩
  obtain ⟨j,hv,hj⟩ := Spread.cover v
  refine le_trans ?_ ((h j).trans (hi n j t ((start_mem hs j).2.trans ht) v hv))
  rw [bell,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hj hC.le]

theorem all_floor (P : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ c C, ∀ n t, 0 ≤ t → Floor (P.path n t) c C := by
  obtain ⟨s,hs,c,C,hc⟩ := late_floor P hb
  obtain ⟨d,hd,A,hA,hl⟩ := scheme_floor P (zero_le_one.trans hs)
  have hp := lt_min hd (hc 0 s le_rfl).amplitude
  refine ⟨min d c,max A C,fun n t ht => ?_⟩
  rcases le_total t s with he|he
  · exact Spread.weaken (show Floor (P.path n t) d A from ⟨hd,hA,hl n t ⟨ht,he⟩⟩)
      hp (min_le_left _ _) (le_max_left _ _)
  exact Spread.weaken (hc n t he) hp (min_le_right _ _) (le_max_right _ _)

theorem uniform_floor (P : Scheme b γ f) (φ : ℕ → ℕ)
    (hb : PowerAngles b β ν₀ (π/2) l D) : UniformFloor (version P φ) := by
  obtain ⟨c,C,h⟩ := all_floor P hb
  have hf := h 0 0 le_rfl
  refine ⟨c,C,fun t _ => ⟨hf.amplitude,hf.exponent,fun v => (le_ciInf ?_).trans (le_max_right _ _)⟩⟩
  exact fun n => (h n _ (le_min (Nat.cast_nonneg n) (le_max_right t _))).lower v

end Continuation.CompactChaos
end FengWangKac.Boltzmann
