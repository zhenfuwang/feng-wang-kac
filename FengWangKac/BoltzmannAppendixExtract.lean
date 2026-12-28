import FengWangKac.BoltzmannAppendixWindowLimit
import FengWangKac.BoltzmannGridCompact

/-! # Simultaneous extraction of a stopping time and a density limit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

open Decay

def jointPrice (b : Angular) (γ C a L : ℝ) :=
  1 + (timePrice b γ C a L + firstPrice C a L 0)

theorem Window.price_pos (h : Window W u T c C a A L) (b : Angular) (γ : ℝ) :
    0 < jointPrice b γ C a L :=
  add_pos_of_pos_of_nonneg one_pos (add_nonneg (timePrice_nonneg _ _ _ _ _)
    (slice_first (h.frozen_slice 0) 0).nonneg)

theorem Window.joint (h : Window W u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hw : ∀ z, W z ≤ full b γ z) (x y : ℝ × Velocity) :
    |Function.uncurry (freeze u T) x - Function.uncurry (freeze u T) y| ≤
      jointPrice b γ C a L * dist x y := by
  have ht := h.frozen_time hb hγ hw y.1 x.1 x.2
  have hs := slice_lipschitz (h.frozen_slice y.1) x.2 y.2
  have hd : |x.1-y.1| ≤ dist x y := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left _ _
  have hv : ‖x.2-y.2‖ ≤ dist x y := by rw [Prod.dist_eq,dist_eq_norm]; exact le_max_right _ _
  refine (abs_sub_le _ (freeze u T y.1 x.2) _).trans ?_
  have hp := (slice_first (h.frozen_slice y.1) 0).nonneg
  refine (add_le_add (ht.trans (mul_le_mul_of_nonneg_left hd (timePrice_nonneg _ _ _ _ _)))
    (hs.trans (mul_le_mul_of_nonneg_left hv hp))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) dist_nonneg

theorem extract_flow (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u, Converges (flows ∘ φ) (stops ∘ φ) u := by
  let Z := fun n => Function.uncurry (extended flows stops n)
  have hu (n) (x : ℝ × Velocity) : |Z n x| ≤ C := by
    have h := (hw n).frozen_slice x.1
    rw [show Z n x = freeze (flows n) (stops n) x.1 x.2 from rfl,abs_of_pos (h.density.pos _)]
    exact (h.bounds.upper _).trans (bell_cap h.bounds.upper_pos.le h.bounds.decay.le _)
  obtain ⟨φ,hφ,q,hq⟩ := approximate_compactness (u := Z) (d := fun _ => 0)
    tendsto_const_nhds ((hw 0).price_pos b γ) hu (fun n x y =>
      (hw n).joint hb hγ (hk.below n) x y |>.trans (le_add_of_nonneg_right le_rfl))
  exact ⟨φ,hφ,Function.curry q,fun t v => hq (t,v)⟩

theorem extract (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ)
    (hu : ∀ n, stops n ≤ T) :
    ∃ (φ : ℕ → ℕ) (τ : ℝ) (u : ℝ → Velocity → ℝ), StrictMono φ ∧ τ ∈ Icc 0 T ∧
      Tendsto (stops ∘ φ) atTop (𝓝 τ) ∧ Converges (flows ∘ φ) (stops ∘ φ) u ∧
      LogSolution b γ u τ c C a A L := by
  obtain ⟨τ,ht,ι,hι,hs⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n, stops n ∈ Icc 0 T from fun n => ⟨(hw n).time,hu n⟩)
  obtain ⟨φ,hφ,u,h⟩ := extract_flow (flows := flows ∘ ι) (stops := stops ∘ ι)
    (fun n => hw (ι n)) (hk.subseq hι) hb hγ
  exact ⟨ι ∘ φ,τ,u,hι.comp hφ,ht,hs.comp hφ.tendsto_atTop,h,
    h.solution (hs.comp hφ.tendsto_atTop) (rates := rates ∘ ι ∘ φ)
      (fun n => hw (ι (φ n))) (hk.subseq (hι.comp hφ)) hb hγ⟩

end Appendix

end FengWangKac.Boltzmann
