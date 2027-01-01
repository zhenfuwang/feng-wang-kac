import FengWangKac.BoltzmannFarDecayPosition

/-! # Nesting of velocity neighborhoods between two angular scales -/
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
namespace AngularWindow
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


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}
variable {w₀ : Tuning κ ν₀} {D₁ η₁ ℓ₁ σ₃ ρ₄ ρ₅ : ℝ}

def zone (R r : ℝ) := min 1 (10*R*√r)

theorem nesting (hw : Gear n κ ν₀ α N H C G c₀ B Y d ε R K J L Q Z₁ r)
    (hr : 0 < r) (hz : ‖z-y‖ ≤ zone R r) (hv : ‖v-z‖ ≤ 5*(Q*(R*r))) :
    ‖v-y‖ ≤ zone R (R*r) := by
  have hg := hw.geometry
  have hq := zero_lt_one.trans_le hg.wide
  have hR : 4 ≤ R := by
    linarith only [hg.enlarge,one_le_mul_of_one_le_of_one_le hg.base hg.band]
  have hR' := zero_lt_one.trans_le hg.radius
  have he : Q^2*r = 1 := by rw [hw.width,← pow_mul]; exact hw.root
  have hq' : Q*r = √r := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hr.le,mul_pow,show Q^2 * r^2 = Q^2*r*r by ring,he,one_mul]
  have hu : 16*R ≤ Q := by linarith only [hR,hg.window,hg.spread,hg.shift]
  have hh : 16*R*√r ≤ 1 := by
    rw [← hq',← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hq.le) hr.le).trans_eq ?_
    rwa [← sq]
  rw [mul_left_comm Q,hq'] at hv
  have h := norm_sub_le_norm_sub_add_norm_sub v z y
  have hz' := hz.trans (min_le_right _ _)
  apply le_min
  · linarith only [hv,h,hz',hh]
  rw [Real.sqrt_mul hR'.le]
  have hs : 2 ≤ √R := (Real.le_sqrt (by norm_num) hR'.le).mpr (by linarith)
  linarith only [hv,h,hz',mul_le_mul_of_nonneg_right hs
    (show 0 ≤ R*√r by positivity),show 0 ≤ R*√r by positivity]

end AngularWindow
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
