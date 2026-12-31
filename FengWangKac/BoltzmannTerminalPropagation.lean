import FengWangKac.BoltzmannTerminalApproach

/-! # Relative entropy across the last time interval, uniformly in particle number -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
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

theorem bound_tail (hP : P.Limit φ u) (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hT : 0 ≤ T) (hu : ∀ t ∈ Icc 0 T, Base (u t) a' d)
    (hg : RegularSlice g a' m L') (hs : 0 ≤ s) (ht : t ∈ Icc s T) (hn : 2 ≤ n) :
    let Z := particles hf hb hγ
    EntropyPair (Z n t) (tensorDensity (u t)) ∧
    entropyAt Z u n t ≤ 2 * (stationaryAt Z g n s + (T-s) * drift m L' b) +
      tailCost P.modulus L' d (u T) g (T-s) := by
  intro Z
  have ht' := hs.trans ht.1
  have hi := hu t ⟨ht',ht.2⟩
  have hj := hu T (right_mem_Icc.mpr hT)
  have hF := (law hf hb hγ hn ht').entropy_reference hf.bounds.upper_pos
    hf.bounds.decay hg.density hg.bounds
  obtain ⟨h₀,h₁⟩ := product_switch hi hg (by omega : 0 < n) hF
  have h₂ : stationaryAt Z g n t ≤ stationaryAt Z g n s + (T-s) * drift m L' b := by
    refine (entropy_growth hf hb hγ hg hn hs ht.1).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (sub_le_sub ht.2 le_rfl)
      (div_nonneg (gainConstant_nonneg _ _ b.second_pos.le) zero_le_two)
  refine ⟨h₀,h₁.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ zero_le_two) ?_)⟩
  refine log_le_log ((enclosed hi hg).sq_pos (hi.min hg.floor))
    ((quotient_change hi hj hg).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))))
  refine (hP.lipschitz ht' hT).trans (mul_le_mul_of_nonneg_left ?_ P.modulus_pos.le)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact sub_le_sub_left ht.1 T

theorem at_end (hP : P.Limit φ u) (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ s ∈ Ioo 0 T, ∃ a' m L' g R, RegularSlice g a' m L' ∧
      2 * velocityEntropy (version P φ s) g + R < ε ∧
      ∀ n, 2 ≤ n → ∀ t ∈ Icc s T, let Z := particles hf hb hγ
        EntropyPair (Z n t) (tensorDensity (version P φ t)) ∧
        entropyAt Z (version P φ) n t ≤ 2 * stationaryAt Z g n s + R := by
  obtain ⟨a',d,g,m,L',hu,hg,hc⟩ := reference hP hT hε
  have hv := version_limit hP
  obtain ⟨s,hs,hb'⟩ := select_time hv hT (hu _ (right_mem_Icc.mpr hT.le)) hg hc
  let D := tailCost P.modulus L' d (version P φ T) g (T-s)
  refine ⟨s,hs,a',m,L',g,2 * ((T-s) * drift m L' b) + D,hg,?_,?_⟩
  · unfold D
    linarith only [hb']
  intro n hn t ht Z
  obtain ⟨hi,he⟩ := bound_tail hv hf hb hγ hT.le hu hg hs.1.le ht hn
  exact ⟨hi,he.trans_eq (by unfold D Z; ring)⟩

end Continuation.Terminal
end FengWangKac.Boltzmann
