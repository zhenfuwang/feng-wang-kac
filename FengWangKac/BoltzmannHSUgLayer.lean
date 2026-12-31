import FengWangKac.BoltzmannHSUgPath

/-! # Canonical time derivatives on the positive half-line -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {J' : Set ℝ}

theorem Stable.restrict (h : Stable I u) (hs : J' ⊆ I) (he : EqOn u u' J') :
    Stable J' u' := by
  constructor
  · intro k d
    obtain ⟨M,hM,hm⟩ := h.estimates k d
    refine ⟨M,hM,fun t ht => ?_⟩
    rw [← he ht]
    exact hm t (hs ht)
  intro k d
  obtain ⟨M,hM,hm⟩ := h.variation k d
  refine ⟨M,hM,fun s hs' t ht => ?_⟩
  rw [← he ht,← he hs']
  exact hm s (hs hs') t (hs ht)

theorem Order.restrict (h : Order I u n) (hs : J' ⊆ I) (he : EqOn u u' J') :
    Order J' u' n := by
  induction n generalizing u u' with
  | zero => exact h.stable.restrict hs he
  | succ n ih =>
    obtain ⟨hu,w,hw,ho⟩ := h
    refine ⟨hu.restrict hs he,w,?_,ih ho (u' := w) (fun _ _ => rfl)⟩
    intro t ht v
    exact ((hw t (hs ht) v).mono hs).congr (fun y hy => congrFun (he hy).symm v)
      (congrFun (he ht).symm v)

/-- Time derivatives taken at fixed velocity. -/
def layer (u : ℝ → Velocity → ℝ) : ℕ → ℝ → Velocity → ℝ
  | 0 => u
  | n+1 => fun t v => deriv (fun s => layer u n s v) t

theorem layer_order (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hτ : 0 < τ) (hT : τ ≤ T) (n k : ℕ) :
    Order (Icc τ T) (layer u n) k := by
  induction n generalizing τ T k with
  | zero =>
    obtain ⟨_,_,_,_,_,hs⟩ := hu T (hτ.le.trans hT)
    exact on_strip hs hγ hb hτ k
  | succ n ih =>
    obtain ⟨_,w,hw,ho⟩ := ih (half_pos hτ) (by linarith : τ/2 ≤ T+1) (k+1)
    refine ho.restrict (Icc_subset_Icc (by linarith) (by linarith)) ?_
    intro t ht
    have hn := Icc_mem_nhds (show τ/2 < t by linarith [ht.1]) (show t < T+1 by linarith [ht.2])
    funext v
    exact ((hw t (mem_of_mem_nhds hn) v).hasDerivAt hn).deriv.symm

theorem layer_next (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ht : 0 < t) (n : ℕ) (v : Velocity) :
    HasDerivAt (fun s => layer u n s v) (layer u (n+1) t v) t := by
  obtain ⟨_,w,hw,_⟩ := layer_order hu hγ hb (half_pos ht)
    (by linarith : t/2 ≤ t+1) n 1
  have hn := Icc_mem_nhds (half_lt_self ht) (show t < t+1 by linarith)
  have he := (hw t (mem_of_mem_nhds hn) v).hasDerivAt hn
  simp only [layer,he.deriv]
  exact he

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
