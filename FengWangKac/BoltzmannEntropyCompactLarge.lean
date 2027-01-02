import FengWangKac.BoltzmannEntropyCompactSpin

/-! # An integrated estimate for the larger Bobylev frequency -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

def large (b : Angular) (ψ : Velocity → ℝ) (ζ : Velocity) :=
  ∫ σ, ψ (splitFreq ζ σ).1 ∂angleLaw b (incoming (ζ,0))

theorem large_eq (hb : b.Cutoff) (ψ : Velocity → ℝ) (hz : ζ ≠ 0) :
    large b ψ ζ = b.mass⁻¹ *
      ∫ σ, partnerRate b 0 0 (-ζ,σ) * charge ψ (-ζ,σ) ∂surface := by
  have hs : speed ((0:Velocity),-ζ) ≠ 0 := by simp [speed,relative,hz]
  have he : incoming ((0:Velocity),-ζ) = incoming (ζ,0) := by simp [incoming,speed,relative]
  rw [large,integral_angleLaw hb,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have ha : -(outgoing ((0:Velocity),-ζ) σ).2 = (splitFreq ζ σ).1 := by
    simp [splitFreq,outgoing,assemble,Boltzmann.center,speed,relative,sub_eq_add_neg,add_comm]
  simp only [partnerRate,charge,ha,full_eq hs,Real.rpow_zero,one_mul,cosine,he,
    smul_eq_mul,angleDensity,mul_assoc,dot]

theorem large_estimate (hb : b.Cutoff) (hfold : b.Folded)
    (hm : Measurable ψ) (hp : ∀ x, 0 ≤ ψ x) (hi : Expected volume ψ J) :
    Expected volume (large b ψ) (8*J) := by
  have h := impact hb hfold hm hp hi.integrable
  let G := fun ζ : Velocity => ∫ σ, partnerRate b 0 0 (ζ,σ) * charge ψ (ζ,σ) ∂surface
  have hG : Integrable G := h.integrable.integral_prod_left
  have he : large b ψ =ᵐ[volume] fun ζ => b.mass⁻¹ * G (-ζ) := by
    have hz : ∀ᵐ ζ : Velocity ∂volume, ζ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hz] with ζ hζ
    exact large_eq hb ψ hζ
  have hi' : Integrable (fun ζ => G (-ζ)) := by
    simpa only [zero_sub] using (integrable_comp_sub_left G (0:Velocity)).mpr hG
  refine ⟨(hi'.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,integral_neg_eq_self G volume]
  have hh : (∫ ζ, G ζ) ≤ b.mass*(8*∫ x, ψ x) :=
    (integral_prod _ h.integrable).symm.le.trans h.le
  rw [← div_eq_inv_mul,div_le_iff₀' hb.mass_pos]
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi.le (by norm_num))
    hb.mass_pos.le)

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
