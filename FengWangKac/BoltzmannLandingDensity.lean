import FengWangKac.BoltzmannLandingHemisphere

/-! # Comparable angular rates on nearby caps away from the grazing pole -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
open Boltzmann (speed)

theorem upper (hb : PowerAngles b β ν₀ (π/2) l D) (e : Direction) :
    ∀ᵐ σ ∂surface, b (dot e σ) ≤ D * (bend e σ)^(-2-ν₀) := by
  have h := (ae_restrict_iff' measurableSet_Ioc).mp (kernel_density hb)
  filter_upwards [(angle_ac e).ae h] with σ he
  have hD := hb.upper_pos
  have hn := bend_nn e σ
  by_cases hz : b (dot e σ) = 0
  · rw [hz]; positivity
  have ht := bend_mem hb.folded hz
  have hp := ht.1
  have hs := mul_le_sin hp.le ht.2
  have hx := (div_le_iff₀ pi_pos).mp
    (by convert hs using 1; ring : 2*bend e σ/π ≤ sin (bend e σ))
  have h₁ := (he ht).trans_le (hb.upper _ ht)
  change 2*π*sin (bend e σ)*b (cos (bend e σ)) ≤ D * bend e σ ^ (-1-ν₀) at h₁
  rw [show cos (bend e σ) = dot e σ from cos_arccos
    (abs_le.mp (abs_dot _ _)).1 (abs_le.mp (abs_dot _ _)).2,
    show -1-ν₀ = -2-ν₀+1 by ring,Real.rpow_add_one hp.ne',← mul_assoc D] at h₁
  apply le_of_mul_le_mul_right _ hp
  refine le_trans ?_ h₁
  rw [mul_comm (b _)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hx,hp]) (b.nonneg _)

theorem lower (hb : PowerAngles b β ν₀ (π/2) l D) (e : Direction) :
    ∀ᵐ σ ∂surface, ∀ δ > (0:ℝ), 0 ≤ dot e σ → bend e σ ≤ 2*δ →
      1 ≤ polarConstant l ν₀ * δ^2 * δ^ν₀ * b (dot e σ) := by
  have h := (ae_restrict_iff' measurableSet_Ioc).mp (kernel_density hb)
  have h₀ : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [(angle_ac e).ae h,(angle_ac e).ae h₀] with σ he ht
  intro δ hd hn hu
  have hh : arccos (dot e σ) ∈ Ioc (0:ℝ) (π/2) :=
    ⟨lt_of_le_of_ne (arccos_nonneg _) ht.symm,arccos_le_pi_div_two.mpr hn⟩
  have hi := polar_lower hb (he hh) hh hd hu
  rwa [cos_arccos (abs_le.mp (abs_dot _ _)).1 (abs_le.mp (abs_dot _ _)).2] at hi

theorem nearby (hs : s < bend e σ₀) (hh : ‖(σ:Velocity)-σ₀‖ ≤ s/8) :
    s/4 < bend e σ ∧ bend e σ₀/4 ≤ bend e σ ∧ bend e σ ≤ 2*(2*bend e σ₀) := by
  have h₁ : bend e σ ≤ 2*‖(e:Velocity)-σ‖ := angle_chord _ _
  have h₂ : bend e σ₀ ≤ 2*‖(e:Velocity)-σ₀‖ := angle_chord _ _
  have h₃ : ‖(e:Velocity)-σ‖ ≤ bend e σ := Fisher.Weighted.chord_le_angle _ _
  have h₄ : ‖(e:Velocity)-σ₀‖ ≤ bend e σ₀ := Fisher.Weighted.chord_le_angle _ _
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (e:Velocity) (σ:Velocity) (σ₀:Velocity)
  have h₆ := norm_sub_le_norm_sub_add_norm_sub (e:Velocity) (σ₀:Velocity) (σ:Velocity)
  rw [norm_sub_rev (σ₀:Velocity) (σ:Velocity)] at h₆
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hs,hh,norm_nonneg ((σ:Velocity)-σ₀)]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
