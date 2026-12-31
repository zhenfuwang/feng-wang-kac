import FengWangKac.BoltzmannHSUgComponent

/-! # Uniform jet estimates and weighted time continuity of spatial derivatives -/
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
theorem Shape.holder (hf : Shape k (d+1) M f) : Holder k 1 M d f := by
  induction d generalizing f with
  | zero =>
    refine ⟨hf.size,hf.continuous,?_⟩
    intro h x hh hx v
    rw [Real.rpow_one]
    exact (hf.first (hx.trans hh.2) v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hf.nonneg) (tail_pos _ _).le)
  | succ d ih =>
    have hi := hf.mono le_rfl (show 2 ≤ d+1+1 by omega) le_rfl
    exact ⟨hf.size,hi.c1,fun ⦃ξ⦄ hξ => ih (hf.component hξ)⟩

theorem Shape.jet (hf : Shape k (d+1) M f) : Jet k d f M :=
  hf.holder.jet

theorem Uniform.jet (h : Uniform I u) (k d : ℕ) :
    ∃ M ≥ 0, ∀ t ∈ I, Jet k d (u t) M := by
  obtain ⟨M,hM,hm⟩ := h k (d+1)
  exact ⟨M,hM,fun t ht => (hm t ht).jet⟩

theorem Uniform.diff (h : Uniform I u) (ht : t ∈ I) : Differentiable ℝ (u t) := by
  obtain ⟨_,_,hm⟩ := h 0 2
  exact (hm t ht).diff

theorem Uniform.smooth (h : Uniform I u) (ht : t ∈ I) : ContDiff ℝ ∞ (u t) := by
  refine contDiff_infty.mpr fun d => ?_
  obtain ⟨_,_,hm⟩ := h 0 (d+1)
  exact (hm t ht).holder.smooth

theorem Lipschitz.jet (h : Lipschitz I u) (k d : ℕ) :
    ∃ M ≥ 0, ∀ s ∈ I, ∀ t ∈ I, Jet k d (u t-u s) (M * |t-s|) := by
  obtain ⟨M,hM,hm⟩ := h k (d+1)
  exact ⟨M,hM,fun s hs t ht => (hm s hs t ht).jet⟩

def spatial (x : Velocity) (u : ℝ → Velocity → ℝ) (t : ℝ) := along x (u t)

theorem Stable.spatial (h : Stable I u) (hx : ‖x‖ ≤ 1) :
    Stable I (spatial x u) := by
  constructor
  · intro k d
    obtain ⟨M,hM,hm⟩ := h.estimates k (d+2)
    exact ⟨M,hM,fun t ht => ((hm t ht).component hx).mono le_rfl (Nat.le_succ _) le_rfl⟩
  intro k d
  obtain ⟨M,hM,hm⟩ := h.variation k (d+2)
  refine ⟨M,hM,fun s hs t ht => ?_⟩
  have he : Spacetime.spatial x u t - Spacetime.spatial x u s = along x (u t-u s) := by
    funext v
    rw [along,fderiv_sub (h.estimates.diff ht _) (h.estimates.diff hs _)]
    rfl
  rw [he]
  exact ((hm s hs t ht).component hx).mono le_rfl (Nat.le_succ _) le_rfl

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
