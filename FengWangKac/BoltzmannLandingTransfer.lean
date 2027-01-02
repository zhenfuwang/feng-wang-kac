import FengWangKac.BoltzmannLandingTotal

/-! # Paying the large deflections at a fine scale with the coarse collision budget -/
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
local notation "spd" => Boltzmann.speed

def factor (l D ν₀ J : ℝ) := cost l D ν₀ * (1/(4*J))^2

theorem factor_pos (hl : 0 < l) (hD : 0 < D) (hJ : 0 < J) (ν₀ : ℝ) :
    0 < factor l D ν₀ J := mul_pos (cost_pos hl hD _) (by positivity)

theorem major_le (hg : Charges b ν₀ G) (hr : 0 < r) (hs : 0 < s)
    (p : Pair) (x : Velocity) (γ : ℝ) :
    portion (major b s) γ (CapMass.cap r) x p ≤
      spd p^γ * (∫ σ, entry b x r s p σ ∂surface) := by
  rw [portion,← integral_const_mul]
  refine integral_mono ((major_part b s).int hg (probe_cap hr) γ x p)
    ((entry_int hg hr hs x p).const_mul _) (fun σ => ?_)
  rw [major,LocalMass.swing,LocalMass.move,entry,mul_left_comm (spd p ^ γ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_self _ (cap_mem _ _).1) (Real.rpow_nonneg (speed_nonneg _) _))
    (wide_nn _ _ _ _)

theorem transfer (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hf : Density f)
    (hr : 0 < r) (hj : 32 ≤ J) (hu : 16*J*r ≤ R)
    (hx : ‖x-y‖ ≤ R/4) (hd : 2*r ≤ ‖x-w‖) (v : Velocity) :
    product f f (v,w) * portion (major b (8*J*r/‖x-w‖)) γ (CapMass.cap r) x (v,w) ≤
      factor l D ν₀ J * bill b γ G ν₀ κ f y R (J*r) (v,w) := by
  have hJ : 0 < J := by linarith
  have hR : 0 < R := by exact (by positivity : 0 < 16*J*r).trans_le hu
  have hw : 0 < ‖x-w‖ := by linarith
  have hp : 0 ≤ product f f (v,w) := mul_nonneg (hf.nonneg _) (hf.nonneg _)
  have h₁ := compare_far (v := v) hb hg hr
    (show 128*r ≤ 4*J*r by linarith [mul_le_mul_of_nonneg_right hj hr.le])
    (by linarith) hx hd
  rw [show 2*(4*J*r) = 8*J*r by ring,
    show r/(4*J*r) = 1/(4*J) by field_simp,
    show 4*J*r/spd (v,w)/4 = J*r/spd (v,w) by ring] at h₁
  have h₂ := (major_le hg hr (by positivity : 0 < 8*J*r/‖x-w‖) (v,w) x γ).trans
    (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg (speed_nonneg _) _))
  have h₃ := bill_covers hg hγ hk he hR (mul_pos hJ hr)
    (by linarith [mul_pos hJ hr]) hf y (v,w)
  refine (mul_le_mul_of_nonneg_left h₂ hp).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left h₃ (factor_pos hb.lower_pos hb.upper_pos hJ ν₀).le))
  unfold arrival factor
  ring

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
