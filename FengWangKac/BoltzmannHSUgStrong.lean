import FengWangKac.BoltzmannHSUgLayer
import FengWangKac.BoltzmannSpreadTime

/-! # A smooth Schwartz-valued solution of the strong equation -/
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
open scoped SchwartzMap

/-- A single sequence of Schwartz-valued functions gives the full time jet of
the solution on the positive half-line. The derivative in this statement is
the derivative in the locally convex topology of Schwartz space. -/
structure Strong (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ)
    (P : ℕ → ℝ → 𝓢(Velocity, ℝ)) : Prop where
  density : ∀ t > 0, ⇑(P 0 t) = u t
  equation : ∀ t > 0, ⇑(P 1 t) = softQ b γ (u t)
  values : ∀ n, ∀ t > 0, ⇑(P n t) = layer u n t
  derivative : ∀ n, ∀ t > 0, HasDerivAt (P n) (P (n+1) t) t
  continuous : ∀ n, ContinuousOn (P n) (Ioi (0:ℝ))
  bounded : ∀ n k d, ∀ τ T : ℝ, 0 < τ → τ ≤ T → ∃ M ≥ 0,
    ∀ t ∈ Icc τ T, SchwartzMap.seminorm ℝ k d (P n t) ≤ M
  variation : ∀ n k d, ∀ τ T : ℝ, 0 < τ → τ ≤ T → ∃ M ≥ 0,
    ∀ s ∈ Icc τ T, ∀ t ∈ Icc τ T, SchwartzMap.seminorm ℝ k d (P n t - P n s) ≤ M * |t-s|

theorem strong (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ P, Strong b γ u P := by
  have ex (n : ℕ) (t : ℝ) : ∃ p : 𝓢(Velocity, ℝ), 0 < t → ⇑p = layer u n t := by
    by_cases ht : 0 < t
    · obtain ⟨P,hP⟩ := (layer_order hu hγ hb ht le_rfl n 0).stable.estimates.represent
      exact ⟨P t,fun _ => hP t (left_mem_Icc.mpr le_rfl)⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose P hP using ex
  have hs (n : ℕ) {τ T : ℝ} (hτ : 0 < τ) (hT : τ ≤ T) := (layer_order hu hγ hb hτ hT n 0).stable
  have hr (n : ℕ) {τ T : ℝ} (hτ : 0 < τ) : Represents (Icc τ T) (P n) (layer u n) :=
    fun t ht => hP n t (hτ.trans_le ht.1)
  refine ⟨P,fun t ht => hP 0 t ht,?_,hP,?_,?_,?_,?_⟩
  · intro t ht
    rw [hP 1 t ht]
    funext v
    exact (Spread.time_derivative hu hb.folded hγ ht v).deriv
  · intro n t ht
    have hi := half_pos ht
    have hg : t/2 ≤ t+1 := by linarith
    have he : Evolves (Icc (t/2) (t+1)) (layer u n) (layer u (n+1)) :=
      fun s hs v => (layer_next hu hγ hb (hi.trans_le hs.1) n v).hasDerivWithinAt
    have hn := Icc_mem_nhds (half_lt_self ht) (show t < t+1 by linarith)
    have hd := he.derivative (convex_Icc _ _) (hs (n+1) hi hg).variation
      (hr n hi) (hr (n+1) hi) (mem_of_mem_nhds hn)
    rw [HasDerivWithinAt,nhdsWithin_eq_nhds.mpr hn] at hd
    exact hd
  · intro n t ht
    have ht' : 0 < t := ht
    have hi := half_pos ht'
    have hg : t/2 ≤ t+1 := by linarith
    have hc := (hs n hi hg).variation.continuous (hr n hi)
    exact (hc.continuousAt (Icc_mem_nhds (half_lt_self ht') (by linarith))).continuousWithinAt
  · intro n k d τ T hτ hT
    obtain ⟨M,hM,hm⟩ := (hs n hτ hT).estimates.jet k d
    refine ⟨M,hM,fun t ht => seminorm_le ?_⟩
    rw [hP n t (hτ.trans_le ht.1)]
    exact hm t ht
  · intro n k d τ T hτ hT
    exact (hs n hτ hT).variation.seminorm (hr n hτ) k d

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
