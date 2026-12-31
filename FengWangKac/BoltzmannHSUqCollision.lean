import FengWangKac.BoltzmannHSUqRates

/-! # Convergence of the collision operators in the Schwartz topology -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
theorem Strongly.fixed (hs : Strongly I flows u) (h : RegularFamily I flows)
    (hu : Uniform I u) (hb : b.Folded) (hγ : VerySoft γ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ I, ∀ v,
      |op b γ (flows n) (flows n) t v - op b γ u u t v| ≤ ε := by
  obtain ⟨M,hM,hm⟩ := h (2*4) (0+2)
  obtain ⟨L,hL,hl⟩ := hu (2*4) (0+2)
  have hp := fee_nonneg b γ 4 0
  let δ := ε/((M+L)*fee b γ 4 0+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * M * fee b γ 4 0 + L * δ * fee b γ 4 0 ≤ ε := by
    have hh : δ*((M+L)*fee b γ 4 0+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hh,hδ]
  filter_upwards [hs (2*4) (0+2) δ hδ] with n hn t ht v
  have ha := (hm n t ht).gap (hl t ht) (hm n t ht) (hl t ht) hb hγ le_rfl (hn t ht) (hn t ht)
  have hh := ((hn t ht).bilinear (hm n t ht) hb hγ le_rfl).add
      ((hl t ht).bilinear (hn t ht) hb hγ le_rfl)
  have hx := (hh.size.bound v).trans he
  rw [← ha,Pi.sub_apply] at hx
  exact hx

theorem RegularFamily.collision (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Icc 0 T)
    (hu : S.Limit φ u) :
    Strongly I (rates S φ) (op b γ (S.representative φ) (S.representative φ)) := by
  have hp := h.uniform (h.pointwise (fun _ ht => (hi ht).1) hu)
  apply h.rate_bounds.strongly (hp.op hp S.base.folded S.soft)
  intro ε hε
  filter_upwards [h.error (fun _ ht => (hi ht).1) hu (half_pos hε),
    (h.convergence hi hu).fixed h hp S.base.folded S.soft (half_pos hε)] with n hn he t ht v
  exact (abs_sub_le _ _ _).trans ((add_le_add (hn t ht v) (he t ht v)).trans_eq (add_halves _))

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
