import FengWangKac.BoltzmannAdaptiveFocusPartner

/-! # Truncating the distance dependent angular aperture at an independent scale -/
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

open FarDecay

theorem discount (hr : 0 < r) (hJ : 0 < J) (hz : J ≤ Z)
    (hd : J^6*r ≤ d) (he : 6*α = ν₀) (κ : ℝ) :
    ∃ A ∈ Icc J Z, A^6*r ≤ d ∧
      A^(-ν₀)*d^(-κ) ≤ r^α*d^(-(κ+α)) + Z^(-ν₀)*d^(-κ) := by
  have hd' := lt_of_lt_of_le (by positivity : 0 < J^6*r) hd
  have hp := hJ.trans_le hz
  rcases le_total (Z^6*r) d with hz'|hz'
  · exact ⟨Z,⟨hz,le_rfl⟩,hz',le_add_of_nonneg_left (by positivity)⟩
  obtain ⟨A,ha,ha'⟩ := root_scale hr hd'
  refine ⟨A,⟨scale_le hr ha.le (hd.trans_eq ha'.symm),scale_le hr hp.le (ha'.trans_le hz')⟩,
    ha'.le,?_⟩
  have ht : A^(-ν₀) = r^α*d^(-α) := by
    rw [← ha',Real.mul_rpow (by positivity) hr.le,← Real.rpow_natCast_mul ha.le,
      mul_left_comm,← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,mul_one]
    congr 1
    push_cast
    linarith
  rw [ht,mul_assoc,← Real.rpow_add hd',show -α + -κ = -(κ+α) by ring]
  exact le_add_of_nonneg_right (by positivity)

theorem partner (hg : Charges b ν₀ G) (hν : ν₀ ∈ Ioo (0:ℝ) 1)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r ψ)
    (he : κ = -(γ+ν₀)) (ha : 6*α = ν₀)
    (hc : ∀ A ∈ Icc (16:ℝ) Z, Allowance ψ f x r A (Z^3) (C*E) E E)
    (hC : 0 ≤ C) (hz : 16 ≤ Z) (hd : 16^6*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ ψ f x w) ≤
      FarDecay.factor G C * E *
        (r^α*FarDecay.weight x f κ α w + Z^(-ν₀)*(‖x-w‖^(γ+ν₀)*f w)) := by
  obtain ⟨A,hA,hd',ht⟩ := AdaptiveFocus.discount hp.radius (by norm_num) hz hd ha κ
  have h := hc A hA
  have h0 : 2 ≤ A := by linarith [hA.1]
  refine (bound hg hν.1 hγ hf hp h h0 (long hA.1) hd').trans ?_
  have hi := fee_bound (by linarith : 1 ≤ A) hA.2 hν (zero_le_one.trans hg.size) hC h.prox
    (le_mul_of_one_le_right h.prox (Real.one_le_rpow (by linarith) hν.1.le))
  have hn := mul_nonneg (FarDecay.factor_pos (one_pos.trans_le hg.size) hC).le h.prox
  rw [show γ+ν₀ = -κ by linarith only [he]]
  refine (mul_le_mul_of_nonneg_right hi
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg w))).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn
  unfold FarDecay.weight
  linarith only [mul_le_mul_of_nonneg_right ht (hf.nonneg w),
    mul_nonneg (Real.rpow_nonneg hp.radius.le α) (hf.nonneg w)]

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
