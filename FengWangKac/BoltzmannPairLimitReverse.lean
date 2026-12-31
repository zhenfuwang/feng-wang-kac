import FengWangKac.BoltzmannPairLimitTransfer

/-! # Two-particle convergence recovered from entropic chaos -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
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
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

theorem gap (hn : 2 ≤ n) (he : ExchangeableDensity F)
    (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f)) (ht : Test J M) :
    |mean F J - (1/2:ℝ) * ∫ p, product f f p * J p| ≤
      (1/2:ℝ) * (√(2*(2:ℝ)*normalizedEntropy F (tensorDensity f)) * M) := by
  have ha := Comparison.read_test ht
  have hm := (hF.marginal hf hn).integrable_left
  have hi : Integrable (tensorDensity f : Configuration 2 → ℝ) :=
    tensorDensity_integrable hf.integrable
  have hh := he.sharp_pinsker hF hf (show 0 < 2 by decide) hn
  simp only [Nat.cast_ofNat] at hh
  rw [Comparison.marginal_mean hn he hf hF ht,← Comparison.read_tensor hf.mass,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    ← integral_sub (ha.int hm) (ha.int hi)]
  refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (by norm_num)
  refine (integral_mono ((ha.int hm).sub' (ha.int hi)).abs
    ((hm.sub' hi).abs.mul_const M) ?_).trans ?_
  · intro V
    dsimp only
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha.bound V) (abs_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hh ht.nonneg

theorem pair_of_point (hu : PositiveDensity (u s)) (h : CompactChaos.Point Z u s)
    (he : ∀ n, 2 ≤ n → ExchangeableDensity (Z n s))
    (hi : ∀ n, 2 ≤ n → EntropyPair (Z n s) (tensorDensity (u s))) :
    PairConvergence Z u s := by
  intro J M ht
  have hl : Tendsto (fun n => entropyAt Z u n s) atTop (𝓝 0) := h
  have hh := (((hl.const_mul (2*2:ℝ)).sqrt).mul_const M).const_mul (1/2:ℝ)
  rw [mul_zero,sqrt_zero,zero_mul,mul_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 2).mono fun n hn => gap hn (he n hn) hu (hi n hn) ht) hh

theorem iff_weak_pair (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    UniformChaos (particles hf.slice hb.folded hγ) u ↔
      WeakPairLimitAE (particles hf.slice hb.folded hγ) u := by
  refine ⟨fun h => ?_,transfer hP hf hb hγ⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hs := (mem_Ioi.mp ht).le
  have he := pair_of_point (version_density hP hs)
    ((CompactChaos.point_ae hP hs).mp (CompactChaos.point h hs))
    (fun n hn => (law hf.slice hb.folded hγ hn hs).symmetric)
    (fun n hn => CompactChaos.finite hP hf hb.folded hγ hn hs)
  exact (he.congr (version_eq hP hs)).weak

end Continuation.PairLimit
end FengWangKac.Boltzmann
