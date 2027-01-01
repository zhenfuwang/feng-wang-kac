import FengWangKac.BoltzmannRibbonPatchRegional

/-! # Integrating a weak distribution inside a fixed velocity ball -/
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

def WeakBalls (f : Velocity → ℝ) (P α X : ℝ) :=
  ∀ R > (0:ℝ), ∀ x, ∀ M > (0:ℝ),
    M^P*volume.real (closedBall x R ∩ {v | M < f v}) ≤ X*R^α

def excessOn (f : Velocity → ℝ) (x : Velocity) (R M : ℝ) :=
  ∫ v in closedBall x R, Superlevel.excess M f v

theorem layer (hf : Density f) (hM : 0 < M) (x : Velocity) (R : ℝ) :
    excessOn f x R M ≤ M*volume.real (closedBall x R ∩ {v | M < f v}) +
      excessOn f x R (2*M) := by
  let E := {v | M < f v}
  have he : MeasurableSet E := measurableSet_lt measurable_const hf.measurable
  have hi : IntegrableOn (E.indicator (fun _ => M)) (closedBall x R) :=
    (integrableOn_const measure_closedBall_lt_top.ne).indicator he
  have hj := (excess_int hf (by positivity : 0 ≤ 2*M)).integrableOn (s := closedBall x R)
  have hh : ∀ v, Superlevel.excess M f v ≤ E.indicator (fun _ => M) v +
      Superlevel.excess (2*M) f v := by
    intro v
    by_cases hv : v ∈ E
    · rw [indicator_of_mem hv]
      unfold Superlevel.excess
      exact max_le (by linarith [le_max_left (f v-2*M) 0]) (by positivity)
    rw [indicator_of_notMem hv,zero_add]
    have hv' : f v ≤ M := le_of_not_gt hv
    exact (max_le (sub_nonpos.mpr hv') le_rfl).trans (excess_nn _ _ _)
  have h := integral_mono (excess_int hf hM.le).integrableOn (hi.add hj) hh
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj,setIntegral_indicator he,setIntegral_const,smul_eq_mul,mul_comm _ M] at h
  exact h

def sumFactor (P : ℝ) := (1-(2:ℝ)^(1-P))⁻¹

theorem sumFactor_pos (hp : 1 < P) : 0 < sumFactor P :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))

theorem step (hM : 0 < M) (hp : 1 < P) (h : M^P*Z ≤ X) :
    M*Z + sumFactor P*X*(2*M)^(1-P) ≤ sumFactor P*X*M^(1-P) := by
  have hh : M*Z ≤ X*M^(1-P) := by
    rw [Real.rpow_sub hM,Real.rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h hM.le)
  have he := inv_mul_cancel₀ (inv_pos.mp (sumFactor_pos hp)).ne'
  rw [Real.mul_rpow (by norm_num) hM.le]
  unfold sumFactor
  linarith only [hh,congrArg (fun z => z*(X*M^(1-P))) he]

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
