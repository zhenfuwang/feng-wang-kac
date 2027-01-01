import FengWangKac.BoltzmannRibbonPatchWeak

/-! # Necessity of local weak velocity bounds at every regular time -/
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

theorem weak_balls_of_bound (hf : Density f) (hb : ∀ᵐ v, f v ≤ B)
    (hB : 0 < B) (hp : 1 < P) (ha : α ∈ Ico (0:ℝ) 2) :
    WeakBalls f P α (max (B^P*(π*4/3)) (B^(P-1))) := by
  intro R hR x M hM
  let E := {v | M < f v}
  have h₁ : 0 ≤ B^P*(π*4/3) := by positivity
  have h₂ : 0 ≤ B^(P-1) := by positivity
  by_cases hm : B ≤ M
  · have h' := hb.mono fun _ hv => not_lt.mpr (hv.trans hm)
    have he : volume E = 0 := by simpa only [E,not_not] using ae_iff.mp h'
    rw [Measure.real,measure_mono_null (inter_subset_right (s := closedBall x R)) he,
      ENNReal.toReal_zero,mul_zero]
    positivity
  have hm' := (lt_of_not_ge hm).le
  rcases le_total R 1 with hr|hr
  · have hv : volume.real (closedBall x R ∩ E) ≤ π*4/3*R^α := by
      refine (measureReal_mono inter_subset_left measure_closedBall_lt_top.ne).trans ?_
      rw [volume_velocity_ball x hR.le,← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hR hr (by push_cast; linarith [ha.2])) (by positivity)
    exact (mul_le_mul (Real.rpow_le_rpow hM.le hm' (by linarith : 0 ≤ P)) hv
      measureReal_nonneg (by positivity)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hi : Integrable (E.indicator (fun _ => M)) := by
    refine hf.integrable.mono' (measurable_const.indicator
      (measurableSet_lt measurable_const hf.measurable)).aestronglyMeasurable ?_
    filter_upwards with v
    by_cases hv : v ∈ E
    · rw [indicator_of_mem hv,Real.norm_of_nonneg hM.le]
      exact (show M < f v from hv).le
    rw [indicator_of_notMem hv,norm_zero]
    exact hf.nonneg _
  have hv : M*volume.real (closedBall x R ∩ E) ≤ 1 := by
    have h := integral_mono hi hf.integrable (fun v => show E.indicator (fun _ => M) v ≤ f v by
      by_cases hv : v ∈ E
      · rw [indicator_of_mem hv]; exact (show M < f v from hv).le
      rw [indicator_of_notMem hv]; exact hf.nonneg _)
    have h' := (setIntegral_le_integral hi (ae_of_all _ (fun v => indicator_nonneg (fun _ _ => hM.le) v))
      (s := closedBall x R)).trans (h.trans hf.mass.le)
    rw [setIntegral_indicator (show MeasurableSet E from measurableSet_lt measurable_const hf.measurable),
      setIntegral_const,smul_eq_mul,mul_comm] at h'
    exact h'
  rw [show M^P = M^(P-1)*M by rw [← Real.rpow_add_one hM.ne',sub_add_cancel],mul_assoc]
  exact mul_le_mul ((Real.rpow_le_rpow hM.le hm' (by linarith : 0 ≤ P-1)).trans
    (le_max_right _ _)) (hv.trans (Real.one_le_rpow hr ha.1))
    (mul_nonneg hM.le measureReal_nonneg) (h₂.trans (le_max_right _ _))

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
