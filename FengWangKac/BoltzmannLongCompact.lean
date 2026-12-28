import FengWangKac.BoltzmannLongSquareRoot
import FengWangKac.BoltzmannLogarithmicRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Finite-window convergence for the same particle family on every time interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def Regular (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) :=
  ∀ T, 0 ≤ T → ∃ c C a A L, LogSolution b γ u T c C a A L

theorem Regular.slice (h : Regular b γ u) (ht : 0 ≤ t) :
    ∃ c C a A L, LogSlice (u t) c C a A L := by
  obtain ⟨c,C,a,A,L,hu⟩ := h t ht
  exact ⟨c,C,a,A,L,hu.slice t (right_mem_Icc.mpr ht)⟩

theorem Regular.density (h : Regular b γ u) (ht : 0 ≤ t) : PositiveDensity (u t) := by
  obtain ⟨_,_,_,_,_,hu⟩ := h.slice ht
  exact hu.density

/-- Fewer than two particles have no collision partners. -/
def particles (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (n : ℕ) : ℝ → State n :=
  if hn : 2 ≤ n then hf.datum.solution hn hb hγ.nonpos else fun _ => hf.datum.initial n

def entropyAt (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (n : ℕ) (t : ℝ) :=
  normalizedEntropy (Z n t) (tensorDensity (u t))

theorem log_vanish (K : ℝ) :
    Tendsto (fun n : ℕ => K*(1+log (n:ℝ))^4/n) atTop (𝓝 0) := by
  have hr : (0:ℝ) < 1/4 := by norm_num
  have ht := (tendsto_rpow_neg_atTop hr).add (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h := ((ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 4).const_mul K
  norm_num at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change K*((n:ℝ)^(-(1/4:ℝ)) + log n/(n:ℝ)^(1/4:ℝ))^4 = _
  rw [Real.rpow_neg (Nat.cast_nonneg _),← one_div,← add_div,div_pow,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
  ring

theorem compact_rate (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (ht : 0 ≤ T) :
    ∃ K, 0 < K ∧ ∀ n, 2 ≤ n →
      FiniteRate (particles hf hb.folded hγ n) u T (K*(1+log (n:ℝ))^4/n) := by
  obtain ⟨_,_,_,_,_,h⟩ := hu T ht
  obtain ⟨K,hK,h'⟩ := h.logarithmic_rate hγ hb
  refine ⟨K,hK,fun n hn => ?_⟩
  have he : particles hf hb.folded hγ n = h.initial.datum.solution hn hb.folded hγ.nonpos := by
    rw [particles,dif_pos hn]
    exact funext (hf.datum.solution_independent h.initial.datum hn hb.folded hγ.nonpos)
  rw [he]
  exact (h' hn).2

end LongTime

end FengWangKac.Boltzmann
