import FengWangKac.BoltzmannMixedDensityLayers

/-! # A weak time bound on excess from separate weak bounds at every radius and height -/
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

theorem Distribution.tail (h : Distribution u s T P α q X)
    (hl : S.Limit φ u) (hs : 0 ≤ s) (hp : 1 < P) (hq : 0 < q) (hX : 0 < X) :
    ∃ Y > (0:ℝ), Tail u s T P α q Y := by
  obtain ⟨p',hp',hp₀⟩ := exists_between hp
  let B := (2:ℝ)^(P-p')
  have hB : 1 < B := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp₀)
  have hB' := one_pos.trans hB
  let ρ := B^(-q)
  have hρ : ρ ∈ Ico (0:ℝ) 1 :=
    ⟨by unfold ρ; positivity,Real.rpow_lt_one_of_one_lt_of_neg hB (neg_neg_of_pos hq)⟩
  have hc := sumFactor_pos hp'
  have h₀ := sub_pos.mpr hρ.2
  refine ⟨X*(sumFactor p')^q*(1-ρ)⁻¹,by positivity,?_⟩
  intro R hR M hM A hA
  let L := A/(sumFactor p')
  have hL : 0 < L := by unfold L; positivity
  have h₁ (n : ℕ) :
      volume.real (above u s T P R (2^n*M) (L*B^n*R^α)) ≤ X/L^q*ρ^n := by
    have hz := h R hR (2^n*M) (by positivity) (L*B^n) (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < (L*B^n)^q by positivity)
    refine hz.trans_eq ?_
    unfold ρ
    rw [Real.mul_rpow hL.le (by positivity),← Real.rpow_natCast_mul hB'.le,
      ← Real.rpow_mul_natCast hB'.le,show -q*(n:ℝ) = -((n:ℝ)*q) by ring,Real.rpow_neg hB'.le]
    field_simp
  have h₂ := MixedDensity.cover (T := T) hl hs hM hR hp' hL P α
  rw [show sumFactor p'*L = A from mul_div_cancel₀ _ hc.ne'] at h₂
  refine (mul_le_mul_of_nonneg_left
    (geometric_union h₂ (fun _ _ ht => ht.1) (by positivity) hρ h₁)
    (Real.rpow_nonneg hA.le q)).trans_eq ?_
  unfold L
  rw [Real.div_rpow hA.le hc.le]
  field_simp

end MixedDensity
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
