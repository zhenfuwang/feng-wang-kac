import FengWangKac.BoltzmannElasticFloorPortion

/-! # Pointwise contact estimate with an incomplete collision reserve -/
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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
namespace Portion

theorem contact_portion (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r ψ)
    (hx : ∀ y, sample ψ f y ≤ sample ψ f x) (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z)
    (hX : X = 1+‖x‖) (hκ : 0 < κ)
    (hB : 1 ≤ B) (hc : ∀ y, ∀ a ≥ (1:ℝ), (∫ v in closedBall y (a*r), f v) ≤ B*a^3*Z)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (hL : 16*A ≤ L) (ht : 2*(K*r) ≤ 1)
    (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ ψ f x w) ≤
      (variationCost B G A L ν₀*Z) * (‖x-w‖^(γ+ν₀)*f w) +
      (κ/(8*X)^3*r^ν₀)*(beam b (K*r) X (aim r f x) x w - removed f κ l ν₀ K r Z x w) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hA' : 2 ≤ A := by linarith [one_le_mul_of_one_le_of_one_le hX' hK]
  have hi := mul_le_mul_of_nonneg_right
    (error hg hf hp hb.exponent.1 hγ hB hZ' hc hA' hL hd) (hf.nonneg w)
  by_cases hw : κ ≤ f w
  · have hj := contact_bound hb hg hγ hf hp hx hZ hZ' hX hκ (fun _ => hw) hB hc hK hA hL ht hd
    have he : removed f κ l ν₀ K r Z x w = loss l ν₀ K r Z x w := by
      by_cases h : w ∈ background x
      · rw [removed,loss,indicator_of_mem (show w ∈ good f κ x from ⟨h,hw⟩),indicator_of_mem h]
      have hh : w ∉ good f κ x := fun h' => h h'.1
      rw [removed,loss,indicator_of_notMem hh,indicator_of_notMem h]
    rwa [he]
  have h₀ : w ∉ good f κ x := fun h => hw h.2
  rw [removed,indicator_of_notMem h₀,sub_zero]
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (hf.nonneg w)
    (grazing_sign hx w b γ (A*r/‖x-w‖))
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hp.radius.le ν₀) h₁
  have h₃ := beam_nn (fun z => (aim_mem hf r x z).1) b (K*r) X x w
  have hr := hp.radius
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) h₃)
  linarith only [hi,h₂]

end Portion
end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
