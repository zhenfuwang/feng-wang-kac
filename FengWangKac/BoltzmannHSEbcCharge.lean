import FengWangKac.BoltzmannHSEbcSplit

/-! # Uniform far-field pressure from the coarser scales alone -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

def allowance (B C α ν₀ : ℝ) :=
  invCost C α (2+ν₀) + invCost B 2 (1+2*ν₀) + 1

theorem kernel_fee (hγ : γ = -2-2*ν₀) (x : Velocity) :
    (fun w => f w * fee γ (x,w)) = kernel f x (1+2*ν₀) := by
  funext w
  change f w * ‖x-w‖^(γ+1) = f w * ‖w-x‖^(-(1+2*ν₀))
  rw [norm_sub_rev,show γ+1 = -(1+2*ν₀) by linarith]

theorem restricted_charge (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hg : BallGrowth f x r C α) (hc : 0 ≤ C)
    (ha : 2+ν₀ < α) (hs : Separation K A L r) (hz : 0 ≤ Z) :
    Expected (volume.restrict (closedBall x (L*r))ᶜ) (charge γ ν₀ B G L A r Z f x)
      (farCost ν₀ B G L A r * allowance B C α ν₀ * Z +
        source G B * r^(3+ν₀) * allowance B C α ν₀) := by
  let μ := volume.restrict (closedBall x (L*r))ᶜ
  have hr := hs.positive
  have hA := hs.mid
  have hG := hb.size
  have hB := hf.one
  have h₁ := add_nonneg (minorCost_nn hs.mid hs.long hG r)
    (mul_nonneg (wide_nn_cost hG) (by positivity : 0 ≤ A^(-ν₀)))
  have h₂ := invCost_nn hc ha
  have h₃ := invCost_nn (zero_le_one.trans hB) (by linarith [hf.below] : 1+2*ν₀ < 2)
  have hu : r ≤ 1 := by nlinarith [hs.short,hs.unit]
  have hw : Expected μ (weightedMass f x ν₀) (B*allowance B C α ν₀) := by
    refine (hg.outside hf.basic hc (by linarith [hf.positive]) ha hr hu
      (le_mul_of_one_le_left hr.le hs.long)).trans ?_
    exact (show invCost C α (2+ν₀)+1 ≤ allowance B C α ν₀ by unfold allowance; linarith).trans
      (le_mul_of_one_le_left (by unfold allowance; positivity) hB)
  have hv : Expected μ (fun w => f w * fee γ (x,w)) (2*B*allowance B C α ν₀) := by
    rw [kernel_fee hγ]
    refine (Slice.kernel_uniform hf x (by linarith [hf.positive] : 0 < 1+2*ν₀)
      (by linarith [hf.below])).trans ?_
    exact (show invCost B 2 (1+2*ν₀)+1 ≤ allowance B C α ν₀ by unfold allowance; linarith).trans
      (le_mul_of_one_le_left (by unfold allowance; positivity) (by linarith))
  have hi := hw.scale (mul_nonneg h₁ hz)
  have hj := hv.scale
    (mul_nonneg (slab_cost_nn hG hf.one) (by positivity : 0 ≤ r^(3+ν₀)))
  exact (hi.add hj).trans (le_of_eq (by unfold farCost source; ring))

theorem restricted_far (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Regular f ν₀ X B P) (hp : Probe r ψ) (hZ : Cap f X r B Z)
    (hs : Separation K A L r) (hκ : 0 ≤ κ₀) (hF : Floor f X κ₀) (hx : Top X ψ f x)
    (hg : BallGrowth f x r C α) (hc : 0 ≤ C) (ha : 2+ν₀ < α) :
    r^ν₀ * (∫ w in (closedBall x (L*r))ᶜ,
      f w * reaction b γ X ψ f x w - κ₀ * reserve b (K*r) X ψ f x w) ≤
      farCost ν₀ B G L A r * allowance B C α ν₀ * Z +
        source G B * r^(3+ν₀) * allowance B C α ν₀ := by
  have hi := (reaction_int hb hγ hf.toSlice hp x).sub
    ((reserve_int hb hp hf.basic hs.radius X x).const_mul κ₀)
  have hj := restricted_charge hb hγ hf.toSlice hg hc ha hs hZ.positive
  rw [← integral_const_mul]
  refine (integral_mono_ae (hi.integrableOn.const_mul _) hj.integrable ?_).trans hj.le
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,
    ae_restrict_of_ae hF] with w hw h₀
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm] at hw
  exact far_price hb hf hp hZ hx hγ hs (le_of_not_ge hw) hκ h₀

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
