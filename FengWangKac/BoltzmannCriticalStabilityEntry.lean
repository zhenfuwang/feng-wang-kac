import FengWangKac.BoltzmannCriticalStabilityBackground

/-! # Cubic and fourth moment control at the comparison time -/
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
namespace CriticalStability
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}

theorem cube (hf : LogSlice f c C a A L) (h : ∀ v, f v ≤ K) :
    Expected volume (fun v => f v^3) (K^2) := by
  have hh : Expected volume f 1 := ⟨hf.density.integrable,hf.density.mass.le⟩
  have hm := hh.scale (sq_nonneg K)
  rw [mul_one] at hm
  have hc := hf.continuous
  refine hm.mono (by fun_prop) (fun v => pow_nonneg (hf.density.pos v).le _) fun v => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf.density.pos v).le (h v) 2)
    (hf.density.pos v).le

theorem Setup.entry (h : Setup b γ ν₀ κ U c₀ I B N M R a ε₀ V n₁ n₂)
    (hl : S.Limit φ u) (hk : κ ∈ Ioo (0:ℝ) 3) (hν : 0 < ν₀)
    (hq : LogSolution b γ q₁ T c C a₁ A L) (he : q₁ 0 = f)
    (hp : AllCuts f κ I) (hi : ∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁)
    (hm : moment (2*(n₂+6)) f ≤ N)
    (hv : ∀ t ∈ Icc (0:ℝ) T, Background (u t) a U c₀) (ht : 1 ≤ T) :
    Expected volume (fun v => q₁ T v^3) ((SharpCooling.upper ν₀ κ V 1)^2) ∧
    Expected volume (Relaxation.weight 4 (q₁ T)) M := by
  have hh := h.bootstrap hl hk hq he hp hi hm hv
  have hs := right_mem_Icc.mpr hq.time
  exact ⟨cube (hq.slice _ hs) fun v =>
    (hh.smoothing _ ⟨zero_lt_one.trans_le ht,le_rfl⟩ v).trans
      (SharpCooling.upper_anti hν hk.2 zero_lt_one ht),
    BalanceTail.Cooling.lower_moment (hq.slice _ hs) (by omega) (hh.moments _ hs) (by omega)⟩

end CriticalStability
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
