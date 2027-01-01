import FengWangKac.BoltzmannFarDecaySummable
import FengWangKac.BoltzmannFarDecayFee

/-! # The far partner estimate at a varying angular aperture -/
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
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}

theorem long (ha : 16 ≤ A) : 16*A ≤ A^6 := by
  have h : 1 ≤ A := by linarith
  exact (mul_le_mul_of_nonneg_right ha (zero_le_one.trans h)).trans
    (by rw [← sq]; exact pow_le_pow_right₀ h (by decide))

theorem partner (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r ψ)
    (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z) (hX : X = 1+‖x‖) (h₀ : 0 < c₀)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ) (ha : 6*α = ν₀)
    (hc : ∀ A ∈ Icc J Z₁, Allowance ψ f x r A (Z₁^3) (C*E) E U)
    (hC : 0 ≤ C) (hu : U ≤ E*Z₁^ν₀)
    (hK : 1 ≤ K) (hJ : 16*X*K ≤ J) (hz : J ≤ Z₁) (hz' : Z₁^6*r = 1)
    (ht : 2*(K*r) ≤ 1) (hd : J^6*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ ψ f x w) ≤
      (factor G C * E * r^α) * weight x f κ α w +
      (c₀/(8*X)^3*r^ν₀)*(beam b (K*r) X (aim r f x) x w - Portion.removed f c₀ l ν₀ K r Z x w) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hj : 16 ≤ J := by linarith only [one_le_mul_of_one_le_of_one_le hX' hK,hJ]
  have hj' : 0 < J := by linarith
  obtain ⟨A,hA,hA',hd',ht'⟩ := discount hp.radius hj' (hj'.trans_le hz) hz' hz hd hk ha
  have hf' := hc _ ⟨hA,hA'⟩
  have hl := part_bound hb hg hγ hf hp hZ hZ' hX h₀ hf' hK (hJ.trans hA)
    (long (hj.trans hA)) ht hd'
  refine hl.trans (add_le_add ?_ le_rfl)
  have hi := fee_bound (by linarith : 1 ≤ A) hA' ⟨hb.exponent.1,hν⟩
    (zero_le_one.trans hg.size) hC hf'.prox hu
  have hn := mul_nonneg (factor_pos (zero_lt_one.trans_le hg.size) hC).le hf'.prox
  rw [show γ+ν₀ = -κ by linarith only [he]]
  refine (mul_le_mul_of_nonneg_right hi
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg w))).trans ?_
  have ht'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' (hf.nonneg w)) hn
  unfold weight
  linarith only [ht'']

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
