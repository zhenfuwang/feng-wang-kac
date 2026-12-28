import FengWangKac.BoltzmannLongClassical

/-! # One particle family for global classical data, with the finite and infinite time conclusions -/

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

open Appendix

/-- The same master equation solution is used at all horizons, also for the
improved estimate when a pair of compatible bounds is available. -/
structure GlobalRates (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ)
    (C a : ℝ) (Z : ∀ n, ℝ → State n) : Prop where
  regular : Regular b γ u
  moments : ∀ t ≥ 0, SameMoments (u t) (u 0)
  master : ∀ n, 2 ≤ n → WeakMaster b γ (u 0) C a (fun t => Z n t)
  compact : CompactRates Z u
  inverse : ∀ T c' C' a' A' L', LogSolution b γ u T c' C' a' A' L' → A' < 2*a' →
    ∃ R > 0, ∀ n, 2 ≤ n → FiniteRate (Z n) u T (R/n)

theorem Regular.global_rates (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) :
    GlobalRates b γ u C a (particles hf hb.folded hγ) := by
  refine ⟨hu,fun t ht => ?_,fun n hn => ?_,compact_rates hu hf hb hγ,?_⟩
  · obtain ⟨_,_,_,_,_,h⟩ := hu _ ht
    exact moments h hb.folded hγ (right_mem_Icc.mpr ht)
  · simp only [particles,dif_pos hn]
    exact hf.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos
  intro T c' C' a' A' L' h hA
  obtain ⟨R,hR,hr⟩ := h.inverse_with_datum hf.datum hb hγ hA
  refine ⟨R,hR,fun n hn => ?_⟩
  rw [particles,dif_pos hn]
  exact (hr n hn).2

theorem GlobalClassical.rates (hu : GlobalClassical b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    GlobalRates b γ u C a (particles hf.slice hb.folded hγ) :=
  (hu.regular hf hb hγ).global_rates hf.slice hb hγ

theorem GlobalClassical.uniform (hu : GlobalClassical b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hi : FisherMonotone u) (ha : AveragingTheorem) :
    let Z := particles hf.slice hb.folded hγ
    GlobalRates b γ u C a Z ∧ Relaxes u (equilibriumDensity (u 0)) ∧
      UniformFloor u ∧ UniformChaos Z u := by
  have h := hu.rates hf hb hγ
  obtain ⟨hr,hl,_⟩ := uniform_in_time h.regular hb hγ hi ha
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary (heat_pos hf.slice) (bulk (u 0))
  exact ⟨h,hr,hl,(transfer h.regular hf.slice hb hγ hg hr hl).2⟩

end LongTime

end FengWangKac.Boltzmann
