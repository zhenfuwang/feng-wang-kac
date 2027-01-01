import FengWangKac.BoltzmannLocalFisherHessian
import FengWangKac.BoltzmannFullRangeClassical

/-! # Uniform Fisher budgets on closed intervals of positive regular times -/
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

open Appendix.ClassicalUpgrade.HigherOrder.Spacetime Partial.Smoothing

theorem on_ball (hf : LogSlice f c C a A L) (hj : Decay.Jet 0 2 f M)
    (hi : Fisher.information f ≤ I) (hk : κ ∈ Ico (2:ℝ) 3) (hR : 0 < R) (x : Velocity) :
    (∫ v in closedBall x R, energyDensity (amplitude f) v) ≤
      max (π*4/3*((1+M)^2/4)) (I/4) * R^(κ-2) := by
  have he := amplitude_energy_int hf
  rcases le_total R 1 with hr|hr
  · refine (integral_mono he.integrableOn
      (integrableOn_const (C := (1+M)^2/4) measure_closedBall_lt_top.ne)
      (energy_upper hf hj)).trans ?_
    rw [setIntegral_const,smul_eq_mul,volume_velocity_ball x hR.le,mul_right_comm,
      ← Real.rpow_natCast R 3]
    refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_trans (by positivity)
      (le_max_left _ _))
    exact Real.rpow_le_rpow_of_exponent_ge hR hr (by push_cast; linarith [hk.2])
  refine (setIntegral_le_integral he (ae_of_all _ fun _ => sq_nonneg _)).trans ?_
  refine le_trans (b := I/4) (by unfold Fisher.information at hi; linarith)
    ((le_max_right _ _).trans (le_mul_of_one_le_right (le_trans (by positivity)
    (le_max_left _ _)) (Real.one_le_rpow hr (sub_nonneg.mpr hk.1))))

theorem regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (h : Partial.LocallyBounded u T)
    (hk : κ ∈ Ico (2:ℝ) 3) :
    ∃ s ∈ Ioo (0:ℝ) T, ∃ X ≥ (0:ℝ), ∀ t ∈ Icc s T, ∀ R > (0:ℝ), ∀ x : Velocity, ∀ n,
      (∫ v in closedBall x R, energyDensity (amplitude (S.path (φ n) t)) v) ≤ X*R^(κ-2) := by
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  obtain ⟨s,t₀,hs,h₀,_,hz⟩ := FullRange.chart hν hb hl ((Superlevel.regular_def ht).mpr h)
  obtain ⟨M,_,hm⟩ := hz 0 3
  refine ⟨s,⟨h₀,hs.1⟩,max (π*4/3*((1+M)^2/4)) (Fisher.information f/4),
    le_trans (by positivity) (le_max_left _ _),?_⟩
  intro t ht' R hR x n
  have hp := h₀.le.trans ht'.1
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) hp
  exact on_ball hf (hm n t ⟨ht'.1,ht'.2.trans hs.2.le⟩).jet (S.information _ hp) hk hR x

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
