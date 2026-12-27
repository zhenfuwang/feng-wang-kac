import FengWangKac.SharpDualGroupCost
import FengWangKac.SharpDualPairs

/-! # Two splittings of a three-group layout -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


def leading (d : Layout N n k) : Split N (n+k) n :=
  flip ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans d)

def trailing (d : Layout N n k) : Split N (n+n) k :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans ((Equiv.sumAssoc _ _ _).trans d)

theorem leading_active (d : Layout N n k) (V : Configuration N) :
    active (leading d) V = V ∘ Layout.first d := rfl

theorem trailing_active (d : Layout N n k) (V : Configuration N) :
    active (trailing d) V = V ∘ Layout.last d := rfl

theorem trailing_first (d : Layout N n k) (V : Configuration N) :
    passive (finSumFinEquiv (m := n) (n := n)) (passive (trailing d) V) =
      V ∘ Layout.first d := by
  funext i
  change V (trailing d (.inl (finSumFinEquiv (.inl i)))) = V (d (.inl i))
  simp only [trailing,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
  rfl

theorem trailing_second (d : Layout N n k) (V : Configuration N) :
    active (finSumFinEquiv (m := n) (n := n)) (passive (trailing d) V) =
      V ∘ Layout.second d := by
  funext i
  change V (trailing d (.inl (finSumFinEquiv (.inr i)))) = V (d (.inr (.inl i)))
  simp only [trailing,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
  rfl

theorem trailing_positive (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hk : 8*((1:ℝ)+4) ≤ k) (d : Layout N n k) :
    ∀ᵐ V ∂law (hf.toPositiveDensity.law : Measure Velocity) N, 0 < ell (active (trailing d) V) :=
  (ell_subsample hl hL zero_lt_one hk hf (Layout.reserve d)).1

theorem first_measurable (d : Layout N n k) :
    Measurable (fun V : Configuration N => V ∘ Layout.first d) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem second_measurable (d : Layout N n k) :
    Measurable (fun V : Configuration N => V ∘ Layout.second d) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

end FengWangKac.Sharp.DualFlux
