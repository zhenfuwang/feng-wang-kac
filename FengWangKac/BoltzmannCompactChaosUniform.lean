import FengWangKac.BoltzmannCompactChaosFloor
import FengWangKac.BoltzmannHSLnLate

/-! # From convergence on a dense set to uniform convergence on the half-line -/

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

theorem point_of_compact (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hd : DenseTimes (particles hf.slice hb.folded hγ) (version P φ))
    (hs : 0 ≤ s) : Point (particles hf.slice hb.folded hγ) (version P φ) s := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact hy.trans_le (finite hP hf hb.folded hγ hn hs).entropy_nonneg
  filter_upwards [compact_small hP hf hb hγ hd s (y/2) (half_pos hy)] with n hn
  exact (hn s (right_mem_Icc.mpr hs)).trans_lt (half_lt_self hy)

theorem uniform (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hd : DenseTimes (particles hf.slice hb.folded hγ) (version P φ)) :
    UniformlySmall (entropyAt (particles hf.slice hb.folded hγ) (version P φ)) := by
  obtain ⟨_,M,a',_,hg⟩ := thermal_stationary P.heat (bulk f)
  have hr := (version_limit hP).relaxes hb
  obtain ⟨c',B,hB⟩ := uniform_floor P φ hb
  have hv := hr.2.sqrt.const_mul (expense M a' c' B)
  rw [sqrt_zero,mul_zero] at hv
  have hD := (hB 0 le_rfl).exponent
  have hK : 0 ≤ 1+1/LongTime.increment a' B :=
    add_nonneg zero_le_one (one_div_nonneg.mpr (increment_pos hg.bounds.decay hD).le)
  refine uniform_transfer (K := 1+1/LongTime.increment a' B)
    (fun T _ => compact_small hP hf hb hγ hd T)
    (fun s hs => frozen hP hf hb.folded hγ hs (point_of_compact hP hf hb hγ hd hs)
      hg.density hg.bounds) hr.1 hv ?_
  intro n hn s hs t hst
  have ht := hs.trans hst
  have hc := compare (n := n) (by omega) hg.density (version_density hP ht)
    (upper_datum hg.density hg.bounds) (hB t ht) (hg.finite hf.slice hb.folded hγ hn ht)
  exact hc.2.trans (add_le_add (mul_le_mul_of_nonneg_left
    (stationary_mono hf.slice hb.folded hγ hg hn hs ht hst) hK) le_rfl)

end Continuation.CompactChaos
end FengWangKac.Boltzmann
