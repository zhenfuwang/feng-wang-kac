import FengWangKac.BoltzmannRibbonPatchArea

/-! # Diameter and velocity localization for the translated cap -/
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

def landing (s r : ℝ) (x w v : Velocity) :=
  {σ : Direction | bend (incoming (x,w)) σ ∈ Ioc s (2*s) ∧
    ‖v-(x-Boltzmann.shift (x,w) σ)‖ ≤ r}

theorem landing_meas (s r : ℝ) (x w v : Velocity) : MeasurableSet (landing s r x w v) :=
  ((bend_meas _) measurableSet_Ioc).inter (measurableSet_le
    (measurable_const.sub (measurable_const.sub (shift_meas _))).norm measurable_const)

theorem lands (h : σ ∈ landing s r x w v) : bend (incoming (x,w)) σ ∈ arc s ‖x-w‖ r ‖x-v‖ := by
  refine ⟨h.1,?_⟩
  change |‖x-v‖-Boltzmann.speed (x,w)*sin (bend (incoming (x,w)) σ / 2)| ≤ r
  rw [← chord]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_right_comm,norm_sub_rev]
  exact h.2

theorem diam (hd : 0 < ‖x-w‖) (h : σ ∈ landing s r x w v)
    (h' : e ∈ landing s r x w v) : ‖(σ:Velocity)-(e:Velocity)‖ ≤ 4*r/‖x-w‖ := by
  have ht : ‖Boltzmann.shift (x,w) σ - Boltzmann.shift (x,w) e‖ ≤ r+r := by
    rw [show Boltzmann.shift (x,w) σ - Boltzmann.shift (x,w) e =
      (v-(x-Boltzmann.shift (x,w) σ))-(v-(x-Boltzmann.shift (x,w) e)) by abel]
    exact (norm_sub_le _ _).trans (add_le_add h.2 h'.2)
  rw [Boltzmann.shift,Boltzmann.shift,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (div_nonneg (speed_nonneg _) two_pos.le)] at ht
  change ‖x-w‖/2 * _ ≤ _ at ht
  exact (le_div_iff₀ hd).mpr (by linarith only [ht])

theorem localize (hd : 0 < ‖x-w‖) (hj : 1 ≤ J) (hr : 0 < r)
    (h : σ ∈ landing (J*r/‖x-w‖) r x w v) : v ∈ closedBall x (2*J*r) := by
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  have hh := le_trans (le_abs_self (‖x-v‖-‖x-w‖*sin (bend (incoming (x,w)) σ/2))) (lands h).2
  have hh' := mul_le_mul_of_nonneg_left
    ((sin_le (half_pos ((show 0 < J*r/‖x-w‖ by have := zero_lt_one.trans_le hj; positivity).trans
      h.1.1)).le).trans (by linarith [h.1.2] : bend (incoming (x,w)) σ/2 ≤ J*r/‖x-w‖)) hd.le
  rw [mul_div_cancel₀ _ hd.ne'] at hh'
  linarith only [hh,hh',mul_le_mul_of_nonneg_right hj hr.le]

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
