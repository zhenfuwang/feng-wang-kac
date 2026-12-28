import FengWangKac.BoltzmannAppendixBootstrap
import FengWangKac.BoltzmannAppendixDiagonal

/-! # Stopping at the physical density bound and excluding premature loss of the quotient estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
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
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

variable {b₀ : Angular}

theorem Orbit.stop (h : Orbit b γ u T s) (hp : 0 < T)
    (hB : 0 < B) (hi : ∀ v, u 0 v < B) :
    ∃ t ∈ Ioc (0:ℝ) T, (∀ r ∈ Icc (0:ℝ) t, ∀ v, u r v ≤ B) ∧
      (t < T → ∃ v, u t v = B) := by
  by_cases he : ∀ r ∈ Icc (0:ℝ) T, ∀ v, u r v ≤ B
  · exact ⟨T,⟨hp,le_rfl⟩,he,fun hf => (lt_irrefl _ hf).elim⟩
  push_neg at he
  obtain ⟨r,hr,v,hv⟩ := he
  obtain ⟨M,hM,hm⟩ := h.physical_tail
  have hw (t) (ht : t ∈ Icc (0:ℝ) T) (w) (hw : B ≤ u t w) :
      ∃ y, ‖y‖ ≤ M/(B/2) ∧ B ≤ u t y := by
    refine ⟨w,?_,hw⟩
    by_contra! hx
    exact (half_lt_self hB).not_ge
      ((hw.trans (hm t ht w)).trans (tail_small hM (half_pos hB) hx.le))
  obtain ⟨t,ht,hl,hk⟩ := first_hit h.joint hi hw hr hv.le
  exact ⟨t,ht,hl,fun _ => hk⟩

structure Stopped (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ)
    (T t s B K : ℝ) : Prop where
  time : t ∈ Ioc (0:ℝ) T
  orbit : Orbit b γ u t s
  cap : ∀ r ∈ Icc (0:ℝ) t, ∀ v, u r v ≤ B
  budget : Budget s u t K
  end_point : t < T → ∃ v, u t v = B

theorem Stopped.reaches (h : Stopped b γ u T t s B K) (ht : t < T) : Reaches (u t) B := by
  obtain ⟨v,hv⟩ := h.end_point ht
  exact fun ε he => ⟨v,hv.symm.trans_le (le_add_of_nonneg_right he.le)⟩

theorem Orbit.stopped (h : Orbit b γ u τ s) (hb : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (hB : 0 < B) (h₀ : ∀ v, u 0 v < B)
    (ha : 0 < A) (hi : ∀ v, profile s (u 0) v ≤ A) (hm : weightedMass s (u 0) ≤ A)
    (ht : τ ∈ Ioc (0:ℝ) T) (hs : Small b₀ γ (ceiling b₀ γ B T A) s)
    (hw : τ < T → ∃ v, ceiling b₀ γ B T A < profile s (u τ) v) :
    ∃ t, Stopped b γ u T t s B (ceiling b₀ γ B T A) := by
  obtain ⟨t,ht',hc,he⟩ := h.stop ht.1 hB h₀
  have hh := h.restrict (Ioc_subset_Icc_self ht')
  have hd := ht'.2.trans ht.2
  have hk := hh.budget hb hdom hc ha hi hm hd hs
  refine ⟨t,⟨ht'.1,hd⟩,hh,hc,hk,fun hlt => he ?_⟩
  refine ht'.2.lt_of_ne fun hte => ?_
  subst τ
  obtain ⟨v,hv⟩ := hw hlt
  exact ((hk t ⟨ht'.1.le,le_rfl⟩).1 v).not_gt hv

end Regularized
end Appendix

end FengWangKac.Boltzmann
