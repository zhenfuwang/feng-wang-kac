import FengWangKac.LandauBootstrapProduct

/-! # A hierarchy of time derivatives which commutes with spatial jets -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bootstrap

open Cut
variable {U : Set ℝ} {F : ℝ → Velocity → ℝ}

theorem Rate.tail (h : Rate U u b) (ho : IsOpen U) (hu : Spatial U u)
    (hb : Spatial U b) (I : Word) :
    Rate U (fun t => partialD I (u t)) (fun t => partialD I (b t)) := by
  intro t ht x
  obtain ⟨s,T,hT,hn,hi⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds ht)
  have hf := hu.regular s (hi (left_mem_Icc.mpr (hT.1.trans hT.2)))
  exact ((hb.mono hi).jet_time hf (fun _ hh => h.integral hb hi hh) hT I x).hasDerivAt hn

def Tower (m : ℕ) (U : Set ℝ) : ℕ → (ℝ → Velocity → ℝ) → Prop
  | 0, u => Layer m U u
  | n+1, u => Layer m U u ∧ ∃ b, Rate U u b ∧ Tower m U n b

theorem Tower.base (h : Tower m₀ U n u) : Layer m₀ U u := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Tower.down (h : Tower m₀ U (n+1) u) : Tower m₀ U n u := by
  induction n generalizing u with
  | zero => exact h.base
  | succ n ih =>
    obtain ⟨ha,b,hb,hc⟩ := h
    exact ⟨ha,b,hb,ih hc⟩

theorem Tower.tail (h : Tower m₀ U n u) (ho : IsOpen U) (I : Word) :
    Tower m₀ U n (fun t => partialD I (u t)) := by
  induction n generalizing u with
  | zero => exact h.base.tail I
  | succ n ih =>
    obtain ⟨ha,b,hb,hc⟩ := h
    exact ⟨ha.tail I,_,hb.tail ho ha.spatial hc.base.spatial I,ih hc⟩

end Bootstrap

end Landau

end FengWangKac
