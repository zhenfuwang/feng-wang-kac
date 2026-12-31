import FengWangKac.BoltzmannJumpGapUniform

/-! # Quantitative selection of a common time for two bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

theorem select_pair {a d : ℝ → ℝ}
    (ha : Expected (volume.restrict (Ioc 0 T)) a (T*M))
    (hd : Expected (volume.restrict (Ioc 0 T)) (fun s => d s ^ 2) B)
    (ha' : ∀ s ∈ Ioc 0 T, 0 ≤ a s) (hT : 0 < T) (hM : 0 ≤ M) (hε : 0 < ε)
    (hc : (M+2)*B ≤ T*ε^2) :
    ∃ s ∈ Ioc 0 T, a s ≤ M+2 ∧ d s ≤ ε := by
  let P := (M+2)/ε^2
  have hp : 0 < P := by unfold P; positivity
  have hh : P*B ≤ T := by
    rw [show P = (M+2)/ε^2 from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact hc
  have hu := ha.add (hd.scale hp.le)
  by_contra! h
  have hi := integrableOn_const (s := Ioc 0 T) (μ := volume)
    (C := M+2) measure_Ioc_lt_top.ne
  have hl : (∫ _ in Ioc 0 T, M+2) ≤ ∫ s in Ioc 0 T, a s + P * d s ^ 2 := by
    refine integral_mono_ae hi hu.integrable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    by_cases hm : a s ≤ M+2
    · have hd' := h s hs hm
      have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hd'.le 2) hp.le
      rw [show P * ε^2 = M+2 by unfold P; exact div_mul_cancel₀ _ (by positivity)] at hq
      exact le_add_of_nonneg_of_le (ha' s hs) hq
    exact le_add_of_le_of_nonneg (le_of_not_ge hm) (by positivity)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hT.le,sub_zero,smul_eq_mul] at hl
  linarith only [hl.trans hu.le,hh,hT]

theorem choose_small (hb : PowerAngles b β ν₀ (π/2) l D) (f : Velocity → ℝ)
    (γ : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ 2*shortfall f b m + 2*scaleUp γ m*δ ≤ ε := by
  obtain ⟨m,hm⟩ := ((shortfall_limit hb f).eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  have hM := scaleUp_nn γ m
  let δ := (ε/2)/(1+2*scaleUp γ m)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨m,δ,hd,?_⟩
  have he : (1+2*scaleUp γ m)*δ = ε/2 := mul_div_cancel₀ _ (by positivity)
  linarith

end Late
end FengWangKac.Boltzmann
