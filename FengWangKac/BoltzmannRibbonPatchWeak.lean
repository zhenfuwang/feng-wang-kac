import FengWangKac.BoltzmannRibbonPatchLayer

/-! # A local weak Morrey estimate implies the radius-dependent criterion -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

open Superlevel

theorem WeakBalls.excess (h : WeakBalls f P α X) (hf : Density f) (hp : 1 < P) (hx : 0 ≤ X) :
    Regional f P α (sumFactor P*X) := by
  intro R hR x M hM
  have hc := sumFactor_pos hp
  let C := sumFactor P*(X*R^α)
  have hC : 0 ≤ C := by unfold C; positivity
  have he (n : ℕ) : excessOn f x R M + C*(2^n*M)^(1-P) ≤
      C*M^(1-P) + excessOn f x R (2^n*M) := by
    induction n with
    | zero => simp only [pow_zero,one_mul,add_comm,le_refl]
    | succ n ih =>
      have hn : 0 < 2^n*M := by positivity
      rw [pow_succ',mul_assoc (2:ℝ) (2^n) M]
      unfold C at ih ⊢
      linarith only [ih,layer hf hn x R,step hn hp (h R hR x _ hn)]
  have ht := (HighTail.tail_tendsto hf hM).const_add (C*M^(1-P))
  rw [add_zero] at ht
  rw [mul_assoc (sumFactor P) X]
  refine ge_of_tendsto' ht fun n => ?_
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ C*(2^n*M)^(1-P))).trans
    ((he n).trans (add_le_add le_rfl (setIntegral_le_integral
      (excess_int hf (by positivity : 0 ≤ 2^n*M)) (ae_of_all _ (excess_nn _ _)))))

theorem of_weak_balls (he : α+(κ-3)*(1-P) = κ) (ha : α < 2) (hp : 1 < P)
    (hx : 0 ≤ X) (hl : S.Limit φ u) (hs : 0 ≤ s)
    (h : ∀ᵐ t ∂volume.restrict (Ioc s T), WeakBalls (u t) P α X) :
    Thin u s T κ := by
  apply thin_of_regional (X := sumFactor P*X) hl hs he ha
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  exact ht.excess (hl.density _ (hs.trans ht'.1.le)) hp hx

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
