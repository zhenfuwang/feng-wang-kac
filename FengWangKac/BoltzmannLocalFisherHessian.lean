import FengWangKac.BoltzmannLocalFisherApproximation
import FengWangKac.BoltzmannHSUacConvex
import FengWangKac.BoltzmannHSUgJets

/-! # A velocity Hessian bound controls the energy density without a common lower tail -/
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
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

open Decay

theorem lower_taylor (hj : Jet 0 2 f M) (v z : Velocity) :
    f (v+z)-f v-fderiv ℝ f v z ≤ M*‖z‖^2 := by
  have hb (w : Velocity) (hw : w ∈ closedBall v ‖z‖) :
      ‖fderiv ℝ f w - fderiv ℝ f v‖ ≤ M*‖z‖ := by
    have h := (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hj.derivative.smooth w) (fun w _ => (hj.derivative.derivative.value w).trans
        (mul_le_of_le_one_right hj.nonneg (Decay.tail_one _ _))) (mem_univ v) (mem_univ w)
    have he : ‖w-v‖ ≤ ‖z‖ := by rw [← dist_eq_norm]; exact mem_closedBall.mp hw
    exact h.trans (mul_le_mul_of_nonneg_left he hj.nonneg)
  have ht := (convex_closedBall v ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => hj.smooth w) hb (mem_closedBall_self (norm_nonneg _))
    (by simp [mem_closedBall,dist_eq_norm] : v+z ∈ closedBall v ‖z‖)
  rw [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← sq] at ht
  exact le_trans (le_abs_self _) ht

theorem energy_upper (hf : LogSlice f c C a A L) (hj : Jet 0 2 f M) (v : Velocity) :
    energyDensity (amplitude f) v ≤ (1+M)^2/4 := by
  have hp := hf.density.pos v
  have hM := hj.nonneg
  have hd : ‖fderiv ℝ f v‖ ≤ (1+M)*√(f v) := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_
    have h (z : Velocity) (hz : ‖z‖ = 1) : -(fderiv ℝ f v z) ≤ (1+M)*√(f v) := by
      have he := lower_taylor hj v (√(f v) • z)
      rw [norm_smul,hz,mul_one,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hp.le,
        map_smul,smul_eq_mul] at he
      apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
      nlinarith only [he,hf.density.pos (v+√(f v) • z),
        congrArg (fun x => (1+M)*x) (sq_sqrt hp.le)]
    rw [Real.norm_eq_abs,abs_le]
    have he := h (-w) (by rw [norm_neg,hw])
    rw [map_neg,neg_neg] at he
    exact ⟨neg_le.mp (h w hw),he⟩
  have hh := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [TimeScore.score_norm hf,mul_pow,mul_pow,sq_sqrt hp.le] at hh
  rw [amplitude_energy hf]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh]

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
