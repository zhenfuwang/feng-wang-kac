import FengWangKac.BoltzmannDynamicCutRate

/-! # Conditioned cutoff dynamics with a separate large-change production term -/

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

open Matching.Tilt

theorem cutPath_eq (hg : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : VerySoft γ) (he : GoodCut b ε) :
    cutPath hg hn hb hγ ε =
      fun t => (particleForm hn (he.part hγ).bounded).flow t (hg.low n) := by
  funext t
  rw [cutPath,regularized_eq hn hb hγ.nonpos he.range.1 he.range.2]

theorem cut_balance (hu : LogSolution b γ u T c C a A L)
    (hp : CenteredPrice b γ c C a L (tailLevel C a) B) (hn : 2 ≤ n)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : GoodCut b ε) (hd : Accurate b γ L c C a A ε n) (k : Fin n) :
    let X := cutPath hu.initial.datum hn hb.folded hγ ε
    Balance n T (B+1) (scaleAlong X u) (termAlong (largeCut b γ ε) X u k) := by
  dsimp only
  rw [cutPath_eq _ hn hb.folded hγ he]
  let hw := (he.part hγ).bounded
  let x := hu.initial.datum.low n
  let X := fun t => (particleForm hn hw).flow t x
  let J := fun t => entropyRate (cutoff b γ ε) (X t) (freeze u T t)
    (fun v => softQ b γ (freeze u T t) v / freeze u T t v) k
  have hx := hu.initial.datum.low_law hu.initial.density hu.initial.bounds hn
  have hs := lowEnergy_sector (tailLevel C a) n
  obtain ⟨_,_,hband⟩ := hx.band
  have hr := hu.reference hb.folded hγ (√(tailLevel C a*n))
  refine balance_of_rate (J' := J) ?_ ?_ ?_ ?_ ?_ ?_
  · refine (flow_continuous hs hn hw hr hband).congr ?_
    intro t ht
    rw [scaleAlong,scaleAlong,freeze_eq u ht]
  · intro t ht
    have hf := hu.slice t ht
    exact add_nonneg ((hx.flow hs hn hw ht.1).entropy hs hf.density hf.bounds).entropy_nonneg
      (by positivity)
  · simp only [scaleAlong,Form.flow_zero]
    exact initial_scale hu.initial.datum hu.initial.density hn
  · intro t ht
    have hj := production_time hu hb.folded hγ hn hw (largeCut_bounded hb hγ ε) hs hband k
    exact (hj.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  · intro t ht
    have h := flow_identity hs hn hw hr hband hx.symmetric k ht
    simpa only [J,X,hw,x,scaleAlong,freeze_eq u ht,
      freeze_eq u (left_mem_Icc.mpr hu.time)] using h
  intro t ht
  rw [show J t = entropyRate (cutoff b γ ε) (X t) (u t)
    (fun v => softQ b γ (u t) v / u t v) k by unfold J; rw [freeze_eq u ht]]
  exact cut_rate (hu.slice t ht) hγ hp hn he hd (hx.flow hs hn hw ht.1) k

end Packets.Dynamic

end FengWangKac.Boltzmann
