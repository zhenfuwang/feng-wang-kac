import FengWangKac.BoltzmannFixedBallFisher

/-! # Translation and Fisher tests on geometric radii without logarithmic loss for moving centers -/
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
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

variable {F F' : (Velocity → ℝ) → Velocity → ℝ → ℝ → Prop}

def anyCenter (F : (Velocity → ℝ) → Velocity → ℝ → ℝ → Prop)
    (u : ℝ → Velocity → ℝ) (s T R A : ℝ) :=
  {t ∈ Ioo s T | ∃ x, F (u t) x R A}

def Moving (F : (Velocity → ℝ) → Velocity → ℝ → ℝ → Prop)
    (u : ℝ → Velocity → ℝ) (T ν : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ a ∈ Ioc (0:ℝ) 1, ∃ B ≥ (1:ℝ), ∃ E : Set ℝ, Grid E a B ∧
    ∀ ε > (0:ℝ), ∃ᶠ A in atTop, ∀ R ∈ E, 0 < R →
      A*volume.real (anyCenter F u s T R A) ≤ ε*R^ν

theorem Moving.weaken (h : Moving F u T ν)
    (h₀ : ∀ t ≥ (0:ℝ), ∀ R > (0:ℝ), ∀ x A, F' (u t) x R A → F (u t) x R A) :
    Moving F' u T ν := by
  obtain ⟨s,hs,a,ha,B,hB,E,hg,h⟩ := h
  refine ⟨s,hs,a,ha,B,hB,E,hg,fun ε hε => ?_⟩
  refine ((h ε hε).and_eventually (eventually_ge_atTop (0:ℝ))).mono ?_
  rintro A ⟨hA,hA'⟩ R hR hr
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_
    (measure_ne_top_of_subset (s:=Ioo s T) ?_ measure_Ioo_lt_top.ne)) hA') (hA _ hR hr)
  · rintro z ⟨hz,x,hx⟩
    exact ⟨hz,x,h₀ z (hs.1.trans hz.1.le) R hr x A hx⟩
  exact fun _ hz => hz.1

theorem moving_of_uniform (h : UniformEnergy u T κ) (ν : ℝ) :
    Moving (Energy κ) u T ν := by
  obtain ⟨s,hs,X,hX,hh⟩ := h
  refine ⟨s,hs,1,⟨one_pos,le_rfl⟩,2,by norm_num,_,MassWindows.binary one_pos,
    fun ε hε => Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (X*4^(κ-2))] with A hA
  intro R _ hr'
  have hn : volume (anyCenter (Energy κ) u s T R A) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc] at hh
    apply measure_mono_null _ (ae_iff.mp hh)
    rintro z ⟨hz',x,hv⟩ hz
    unfold Energy at hv
    have hw := hz (Ioo_subset_Ioc_self hz') (4*R) (by positivity) x
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr'.le,← mul_assoc] at hw
    exact hv.not_ge (hw.trans (mul_le_mul_of_nonneg_right hA (by positivity)))
  rw [measureReal_def,hn,ENNReal.toReal_zero,mul_zero]
  positivity

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
