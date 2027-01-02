import FengWangKac.BoltzmannFarDecayDamping

/-! # Collision partners on measurable velocity sets -/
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
namespace Diffuse
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}

/-- A positive amount of occupied volume away from each center. The set
can depend on both the center and the density. The factor in the height
absorbs the loss in the kinetic power on a large ball. -/
def Patch (f : Velocity → ℝ) (M c₀ δ ρ : ℝ) : Prop :=
  ∀ x : Velocity, ∃ Ω : Set Velocity, MeasurableSet Ω ∧ δ ≤ volume.real Ω ∧
    ∀ w ∈ Ω, ‖w‖ ≤ M ∧ ρ < ‖x-w‖ ∧ c₀*M^3 ≤ f w

theorem geometry (hM : 1 ≤ M) (hw : ‖w‖ ≤ M) (hX : X = 1+‖x‖) :
    ‖x-w‖ ≤ 8*(M*X) := by
  rw [hX]
  nlinarith only [norm_sub_le x w,hM,hw,norm_nonneg x,
    mul_le_mul_of_nonneg_right hM (norm_nonneg x)]

theorem weight_lower (hM : 1 ≤ M) (hX : X = 1+‖x‖) (hw : ‖w‖ ≤ M)
    (hd : 0 < ‖x-w‖) (hc : 0 < c₀) (hγ : VerySoft γ) (hf : c₀*M^3 ≤ f w) :
    c₀/(8*X)^3 ≤ f w * ‖x-w‖^γ := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hh : 1 ≤ 8*(M*X) := by linarith [one_le_mul_of_one_le_of_one_le hM hX']
  have h₁ := Real.rpow_le_rpow_of_nonpos hd (geometry hM hw hX)
    (hγ.2.trans (by norm_num : (-2:ℝ) ≤ 0))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hh hγ.1.le
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat] at h₂
  refine le_trans (le_of_eq ?_) (mul_le_mul hf (h₂.trans h₁) (by positivity)
    ((show 0 ≤ c₀*M^3 by positivity).trans hf))
  field_simp

def debit (Ω : Set Velocity) (l ν₀ K r Z : ℝ) :=
  Ω.indicator (fun _ => bandFloor l ν₀ * (K*r)^(-ν₀)*Z)

theorem finite (ho : ∀ w ∈ Ω, ‖w‖ ≤ M) : volume Ω ≠ ⊤ :=
  measure_ne_top_of_subset (show Ω ⊆ closedBall 0 M from
    fun w hw => mem_closedBall_zero_iff.mpr (ho w hw)) measure_closedBall_lt_top.ne

theorem debit_int (hm : MeasurableSet Ω) (ho : ∀ w ∈ Ω, ‖w‖ ≤ M) (l ν₀ K r Z : ℝ) :
    Integrable (debit Ω l ν₀ K r Z) :=
  (integrableOn_const (finite ho)).integrable_indicator hm

theorem debit_bound (hm : MeasurableSet Ω) (ho : ∀ w ∈ Ω, ‖w‖ ≤ M)
    (hd : ∀ w ∈ Ω, d < ‖x-w‖) (hδ : δ ≤ volume.real Ω)
    (hl : 0 < l) (hs : 0 < K*r) (hZ : 0 ≤ Z)
    (h₁ : negative l₃ ν₀ / 2 ≤ δ * bandFloor l ν₀) :
    negative l₃ ν₀ / 2 * (K*r)^(-ν₀)*Z ≤
      (∫ w in (closedBall x d)ᶜ, debit Ω l ν₀ K r Z w) := by
  have he : (∫ w in closedBall x d, debit Ω l ν₀ K r Z w) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
    exact indicator_of_notMem (show w ∉ Ω from fun h => (hd w h).not_ge hw) _
  have hi := integral_add_compl (s := closedBall x d) measurableSet_closedBall
    (debit_int hm ho l ν₀ K r Z)
  rw [he,zero_add] at hi
  rw [hi,debit,integral_indicator hm,setIntegral_const,smul_eq_mul,← mul_assoc,← mul_assoc]
  have hp := bandFloor_pos hl ν₀
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h₁.trans (mul_le_mul_of_nonneg_right hδ hp.le)) (by positivity)) hZ

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
