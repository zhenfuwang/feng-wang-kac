import FengWangKac.BoltzmannDiffuseEntropy

/-! # Positive occupied volume under a joint entropy and energy budget -/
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

def occupied (f : Velocity → ℝ) (M a : ℝ) := closedBall (0:Velocity) M ∩ {v | a ≤ f v}

theorem pointwise (hf : PositiveDensity f) (hM : 1 ≤ M) (ha : 0 ≤ a) (v : Velocity) :
    f v ≤ M⁻¹ * expense f v +
      ((closedBall 0 M).indicator (fun _ => a) v +
        (occupied f M a).indicator (fun _ => exp M) v) := by
  have hm := zero_lt_one.trans_le hM
  have hp := hf.pos v
  obtain ⟨he,hg⟩ := expense_lower hp
  have hn := mul_nonneg (inv_nonneg.mpr hm.le)
    ((mul_nonneg (sq_nonneg ‖v‖) hp.le).trans he)
  have hl := indicator_nonneg (s := closedBall (0:Velocity) M)
    (f := fun _ => a) (fun _ _ => ha) v
  have hr := indicator_nonneg (s := occupied f M a)
    (f := fun _ => exp M) (fun _ _ => (exp_pos _).le) v
  by_cases hb : v ∈ closedBall (0:Velocity) M
  · by_cases hh : a ≤ f v
    · rcases le_total (f v) (exp M) with h|h
      · rw [indicator_of_mem (show v ∈ occupied f M a from ⟨hb,hh⟩)]
        exact h.trans ((le_add_of_nonneg_left hl).trans (le_add_of_nonneg_left hn))
      refine le_add_of_le_of_nonneg ?_ (add_nonneg hl hr)
      rw [le_inv_mul_iff₀ hm]
      exact (mul_le_mul_of_nonneg_right ((le_log_iff_exp_le hp).mpr h) hp.le).trans hg
    rw [indicator_of_mem hb]
    exact (le_of_not_ge hh).trans ((le_add_of_nonneg_right hr).trans (le_add_of_nonneg_left hn))
  rw [mem_closedBall_zero_iff,not_le] at hb
  refine le_add_of_le_of_nonneg ?_ (add_nonneg hl hr)
  rw [le_inv_mul_iff₀ hm]
  exact (mul_le_mul_of_nonneg_right
    (hb.le.trans (by nlinarith : ‖v‖ ≤ ‖v‖^2)) hp.le).trans he

theorem volume_estimate (hf : PositiveDensity f) (hfm : Measurable f) (he : Expected volume (expense f) H)
    (hM : 1 ≤ M) (ha : 0 ≤ a) :
    1 ≤ M⁻¹ * H +
      (volume.real (closedBall (0:Velocity) M)*a + volume.real (occupied f M a)*exp M) := by
  have hm : MeasurableSet (occupied f M a) :=
    measurableSet_closedBall.inter (measurableSet_le measurable_const hfm)
  have hl : Integrable ((closedBall (0:Velocity) M).indicator (fun _ => a)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hr : Integrable ((occupied f M a).indicator (fun _ => exp M)) :=
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left
      (measure_closedBall_lt_top (x := (0:Velocity)) (r := M)).ne)).integrable_indicator hm
  have hi : Integrable (fun v => (closedBall (0:Velocity) M).indicator (fun _ => a) v +
      (occupied f M a).indicator (fun _ => exp M) v) := hl.add hr
  have h : (∫ v, f v) ≤ ∫ v, M⁻¹ * expense f v +
      ((closedBall (0:Velocity) M).indicator (fun _ => a) v +
        (occupied f M a).indicator (fun _ => exp M) v) :=
    integral_mono hf.integrable ((he.integrable.const_mul M⁻¹).add hi)
    (pointwise hf hM ha)
  rw [hf.mass,integral_add (he.integrable.const_mul _) hi,integral_const_mul,
    integral_add hl hr,integral_indicator measurableSet_closedBall,integral_indicator hm,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left he.le (by positivity)) le_rfl)

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
