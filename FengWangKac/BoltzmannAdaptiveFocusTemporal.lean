import FengWangKac.BoltzmannAdaptiveFocusBarrier

/-! # A finite growth cost and a positive fraction of damping rule out terminal high values -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace AdaptiveFocus
open LocalMass.Interior CriticalBand CapMass

open scoped NNReal

theorem exclude {Y' : ℝ → ℝ} {k₀ : ℝ≥0} {I' : Set ℝ}
    (hd : 0 < d) (hr : 0 < r) (hC : 0 ≤ C) (hc : C*d ≤ ε)
    (hK : 0 < K) (hε : 0 < ε) (hμ : 0 < μ) (hD : D = (C*d+K)/μ)
    (ht : t-s = d*r^ν)
    (hv : LipschitzOnWith k₀ Y' (Icc s t))
    (hI : MeasurableSet I') (hi : I' ⊆ Ioo s t) (hm : μ*r^ν ≤ volume.real I')
    (h₀ : Y' s ≤ K*r^κ)
    (he : ∀ᵐ a ∂volume.restrict (Ioc s t), ε*r^κ ≤ Y' a →
      r^ν*deriv Y' a ≤ C*r^κ ∧ (a ∈ I' → r^ν*deriv Y' a ≤ -(D*r^κ))) :
    Y' t ≤ 2*ε*r^κ := by
  by_contra! h
  have hst : s ≤ t := sub_nonneg.mp (by rw [ht]; positivity)
  have hd' : 0 < D := by rw [hD]; positivity
  have hp : 0 < r^ν := by positivity
  have h₁ : ∀ a ∈ Icc s t, ε*r^κ ≤ Y' a := by
    refine persist hv (d := C*r^κ/r^ν) (by positivity) ?_ ?_
    · filter_upwards [he] with a ha
      exact fun hz => (le_div_iff₀' hp).mpr (ha hz).1
    rw [ht,show C*r^κ/r^ν*(d*r^ν) = C*d*r^κ by field_simp]
    linarith only [h,mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr.le κ)]
  have h₂ : Y' t - Y' s ≤ (t-s)*(C*r^κ/r^ν) - volume.real I' * (D*r^κ/r^ν) := by
    refine integrate hst hv hI (hi.trans Ioo_subset_Ioc_self) ?_
    filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with a ha ha'
    obtain ⟨h₃,h₄⟩ := ha (h₁ a (Ioc_subset_Icc_self ha'))
    refine ⟨(le_div_iff₀' hp).mpr h₃,fun hz => ?_⟩
    rw [← sub_div,le_div_iff₀' hp]
    exact (h₄ hz).trans (by linarith [mul_nonneg hC (Real.rpow_nonneg hr.le κ)])
  have h₃ := h₂.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ D*r^κ/r^ν)) _)
  rw [ht,hD,show d*r^ν*(C*r^κ/r^ν) - μ*r^ν*((C*d+K)/μ*r^κ/r^ν) =
    -(K*r^κ) by field_simp; ring] at h₃
  linarith only [h₀,h,h₃,show 0 < 2*ε*r^κ by positivity]

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
