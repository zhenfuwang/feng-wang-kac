import FengWangKac.BoltzmannMixedDensityTail

/-! # Critical scaling on the time intervals associated with a ball radius -/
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
namespace MixedDensity
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch Superlevel FisherRate

theorem Tail.scale (h : Tail u s T P α q X)
    (he : α+(κ-3)*(1-P) = κ+ν/q) (hq : 0 < q)
    (hH : 0 < H) (hr : 0 < r) (hd : 0 < δ) (hB : 0 < B) :
    (B/(H^α*δ^(1-P)))^q *
      volume.real (layers u s T (H*r) (δ*r^(κ-3)) (B*r^κ)) ≤ X*r^ν := by
  let Y := B/(H^α*δ^(1-P))
  have hY : 0 < Y := by unfold Y; positivity
  have h₁ : Y/r^(ν/q)*(H*r)^α*(δ*r^(κ-3))^(1-P) = B*r^κ := by
    rw [Real.mul_rpow hH.le hr.le,Real.mul_rpow hd.le (by positivity),← Real.rpow_mul hr.le]
    have h₂ : r^α*r^((κ-3)*(1-P))=r^κ*r^(ν/q) := by
      rw [← Real.rpow_add hr,he,Real.rpow_add hr]
    calc
      _ = Y*H^α*δ^(1-P)/r^(ν/q)*(r^α*r^((κ-3)*(1-P))) := by ring
      _ = _ := by rw [h₂]; unfold Y; field_simp
  have h₃ := h (H*r) (by positivity) (δ*r^(κ-3)) (by positivity) (Y/r^(ν/q)) (by positivity)
  rw [h₁,Real.div_rpow hY.le (by positivity),← Real.rpow_mul hr.le,
    div_mul_cancel₀ _ hq.ne',div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₃
  exact h₃

theorem Tail.shrink (h : Tail u s T P α q X) (hs : s ≤ τ) : Tail u τ T P α q X := by
  intro r hr M hM A hA
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_
    (measure_ne_top_of_subset (s := Ioo s T) ?_ measure_Ioo_lt_top.ne)) (by positivity))
    (h r hr M hM A hA)
  · exact fun _ ht => ⟨Ioo_subset_Ioo hs le_rfl ht.1,ht.2⟩
  exact fun _ ht => ht.1

end MixedDensity
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
