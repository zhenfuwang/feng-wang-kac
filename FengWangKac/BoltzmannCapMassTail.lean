import FengWangKac.BoltzmannCapMassLoss
import FengWangKac.BoltzmannHSEbcPower

/-! # Cutoff potentials and the loss term integrated over the outer region -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

open LocalMass.Interior

def outer (f : Velocity → ℝ) (x : Velocity) (κ s : ℝ) :=
  (closedBall x s)ᶜ.indicator (LocalMass.Interior.kernel f x κ)

theorem outer_nonneg (hf : Density f) (x : Velocity) (κ s : ℝ) (v : Velocity) :
    0 ≤ outer f x κ s v :=
  indicator_nonneg (fun _ _ => kernel_nn hf _ _ _) v

theorem outer_cost (hg : BallGrowth f x r C α) (hf : Density f)
    (hc : 0 ≤ C) (hκ : 0 < κ) (ha : κ < α) (hr : 0 < r) (hu : r ≤ 1)
    (hs : r ≤ s) :
    Expected volume (outer f x κ s) (invCost C α κ + 1) := by
  have h := hg.outside hf hc hκ ha hr hu hs
  refine ⟨integrable_indicator_iff measurableSet_closedBall.compl |>.mpr h.integrable,?_⟩
  rw [outer, integral_indicator measurableSet_closedBall.compl]
  exact h.le

theorem outer_eq (he : κ = -(γ+ν₀)) (f : Velocity → ℝ) (x : Velocity) (s : ℝ) :
    (∫ w in (closedBall x s)ᶜ, ‖x-w‖^(γ+ν₀)*f w) =
      ∫ w, outer f x κ s w := by
  rw [outer,integral_indicator measurableSet_closedBall.compl]
  exact integral_congr_ae (ae_of_all _ fun w => by
    dsimp only
    rw [LocalMass.Interior.kernel,he,neg_neg,norm_sub_rev x,mul_comm])

def tailCost (γ ν₀ G : ℝ) := G*(1/2:ℝ)^(γ+ν₀)

theorem outer_test (hf : Density f) (hb : Charges b ν₀ G)
    (hγ : VerySoft γ) (hν : ν₀ < 1) (hr : 0 < r) (hL : 4 ≤ L)
    (he : κ = -(γ+ν₀)) (p : Pair) :
    r^ν₀ * -((localPairs x L r)ᶜ.indicator (tested b γ (cap r) f x) p) ≤
      tailCost γ ν₀ G*((closedBall x r).indicator f p.1 * outer f x κ (L*r) p.2) := by
  have hG := zero_le_one.trans hb.size
  have hK : 0 ≤ tailCost γ ν₀ G := by unfold tailCost; positivity
  have h₀ := mul_nonneg hK (mul_nonneg
    (indicator_nonneg (s := closedBall x r) (fun z _ => hf.nonneg z) p.1)
    (outer_nonneg hf x κ (L*r) p.2))
  by_cases hp : p ∈ (localPairs x L r)ᶜ
  · rw [indicator_of_mem hp,tested,← mul_neg,mul_left_comm (r^ν₀)]
    have hp' : L*r < ‖x-p.2‖ := lt_of_not_ge hp
    have hm : 0 ≤ product f f p := mul_nonneg (hf.nonneg _) (hf.nonneg _)
    by_cases hv : p.1 ∈ closedBall x r
    · have hw : p.2 ∈ (closedBall x (L*r))ᶜ := by
        simpa only [mem_compl_iff,mem_closedBall,dist_comm p.2,dist_eq_norm,not_le] using hp'
      rw [indicator_of_mem hv,outer,indicator_of_mem hw,LocalMass.Interior.kernel,he,neg_neg,norm_sub_rev p.2]
      rw [mem_closedBall,dist_eq_norm] at hv
      refine (mul_le_mul_of_nonneg_left (partner_loss hb hγ hν hr
        ((mul_le_mul_of_nonneg_right hL hr.le).trans hp'.le) hv) hm).trans_eq ?_
      unfold tailCost product
      ring
    rw [mem_closedBall,dist_eq_norm,not_le] at hv
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hm (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (neg_nonpos.mpr (outside_loss b hr hv.le γ)))) h₀
  rw [indicator_of_notMem hp,neg_zero,mul_zero]
  exact h₀

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
