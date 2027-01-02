import FengWangKac.BoltzmannLandingGrid

/-! # An integral covering estimate with no overlap assumption -/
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

open RadialPressure

theorem covers (hR : 0 < R) (hz : 0 < Z) (ht : θ = 1/(16*Z))
    (hw : w ∈ shell x e θ R) :
    ∃ i ∈ sites Z, w ∈ closedBall (center x e R Z i) (R/Z/2) := by
  have hh := (mem_band.mp hw.1).2
  let d := ⟪(e:Velocity),x-w⟫_ℝ
  have hd : |d| ≤ 2*R := (abs_real_inner_le_norm _ _).trans (by
    rw [unit_norm,one_mul];exact hh)
  obtain ⟨i,hi,h₁⟩ := round_axis hR hz hd
  have h₂ : ‖Transverse.side e (x-w)‖ ≤ R/Z/4 := by
    rw [Transverse.sine_scale]
    refine (mul_le_mul_of_nonneg_left
      (show Transverse.sine e (incoming (x,w)) ≤ θ from hw.2) (norm_nonneg _)).trans ?_
    rw [ht]
    refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/(16*Z))).trans ?_
    field_simp
    linarith
  refine ⟨i,hi,?_⟩
  rw [mem_closedBall,dist_comm,dist_eq_norm,
    show center x e R Z i-w = Transverse.side e (x-w) +
      (d-posAt R Z i) • (e:Velocity) by unfold center Transverse.side d;rw [sub_smul];abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs]
  linarith

theorem cover_sum (hf : Density f) (hR : 0 < R) (hz : 0 < Z)
    (ht : θ = 1/(16*Z)) (x : Velocity) (e : Direction) :
    (∫ w in shell x e θ R, f w) ≤
      ∑ i ∈ sites Z, mass f (center x e R Z i) (R/Z/2) := by
  let g := fun i => (closedBall (center x e R Z i) (R/Z/2)).indicator f
  have hg (i : ℕ) : Integrable (g i) := hf.integrable.indicator measurableSet_closedBall
  have hn (w : Velocity) (i : ℕ) : 0 ≤ g i w :=
    indicator_nonneg (fun _ _ => hf.nonneg _) _
  rw [← integral_indicator (shell_meas _ _ _ _)]
  refine le_trans (b := ∫ w, ∑ i ∈ sites Z, g i w) ?_ ?_
  · refine integral_mono (hf.integrable.indicator (shell_meas _ _ _ _))
      (integrable_finset_sum _ (fun i _ => hg i)) fun w => ?_
    by_cases hw : w ∈ shell x e θ R
    · obtain ⟨i,hi,hc⟩ := covers hR hz ht hw
      rw [indicator_of_mem hw,← show g i w = f w from indicator_of_mem hc f]
      exact Finset.single_le_sum (f := fun i => g i w) (fun i _ => hn w i) hi
    rw [indicator_of_notMem hw]
    exact Finset.sum_nonneg (fun i _ => hn w i)
  rw [integral_finset_sum _ (fun i _ => hg i)]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => integral_indicator measurableSet_closedBall)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
