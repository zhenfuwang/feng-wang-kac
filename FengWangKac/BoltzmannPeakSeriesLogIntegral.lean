import FengWangKac.BoltzmannPeakSeriesClipping

/-! # A logarithmic integral controlled by clipped height and the reciprocal estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

theorem tail_small {Y : ℝ → ℝ} (hi : IntegrableOn Y (Ioo s T))
    (ht : s < T) (hε : 0 < ε) :
    ∃ d > (0:ℝ), s ≤ T-d ∧ (∫ t in Ioc (T-d) T, Y t) < ε := by
  have hi' : IntegrableOn Y (Ioc s T) := by
    rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hi
  have h (t : ℝ) (h₀ : s ≤ t) (h₁ : t ≤ T) : IntervalIntegrable Y volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀).mpr
      (hi'.mono_set (Ioc_subset_Ioc_right h₁))
  have hc := intervalIntegral.continuousOn_primitive_interval' (h T ht.le le_rfl) left_mem_uIcc
  rw [uIcc_of_le ht.le] at hc
  obtain ⟨δ,hδ,hw⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hδ (sub_pos.mpr ht))
  have hs : s ≤ T-d := by linarith only [(lt_min_iff.mp hd').2]
  have hb := hw T (right_mem_Icc.mpr ht.le) (T-d) ⟨hs,sub_le_self _ hd.le⟩ (by
    rw [Real.dist_eq,sub_sub_cancel,abs_of_pos hd]
    exact (lt_min_iff.mp hd').1)
  rw [Real.dist_eq,intervalIntegral.integral_interval_sub_left
    (h T ht.le le_rfl) (h _ hs (sub_le_self _ hd.le)),
    intervalIntegral.integral_of_le (sub_le_self _ hd.le)] at hb
  exact ⟨d,hd,hs,(le_abs_self _).trans_lt hb⟩

theorem log_mass (ha : 0 < a) (hd : a ≤ d) (T : ℝ) :
    (∫ t in Ioc (T-d) (T-a), (T-t)⁻¹) = log d-log a := by
  rw [← intervalIntegral.integral_of_le (sub_le_sub_left hd T),
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹),sub_sub_cancel,sub_sub_cancel,
    integral_inv_of_pos ha (ha.trans_le hd),Real.log_div (ha.trans_le hd).ne' ha.ne']

def accumulated (u : ℝ → Velocity → ℝ) (A s T : ℝ) (n : ℕ) :=
  ∫ t in Ioc s T, clipped A u n t

theorem integrated (hl : S.Limit φ u) (hA : A ∈ Ioo (0:ℝ) 1)
    (hX : 0 < X) (ha : 0 < a) (hd : a ≤ d) (hs : s ≤ T-d)
    (hi : IntegrableOn (test A T u) (Ioc (T-d) T))
    (hn : X^(1-A) ≤ a*increasing A^n) :
    log d-log a ≤ (X^(1-A))⁻¹*accumulated u A s T n +
      X*(∫ t in Ioc (T-d) T, test A T u t) := by
  let J := Ioc (T-d) (T-a)
  have h₀ : J ⊆ Ioc (T-d) T := Ioc_subset_Ioc_right (sub_le_self _ ha.le)
  have h₁ : J ⊆ Ioc s T := h₀.trans (Ioc_subset_Ioc_left hs)
  have hp := clipped_int hl hA.1 n s T
  let B := (X^(1-A))⁻¹
  have hb : 0 < B := by unfold B; positivity
  have hc := (hp.mono_set h₁).const_mul B
  have ht := (hi.mono_set h₀).const_mul X
  have hj : IntegrableOn (fun t => (T-t)⁻¹) J := by
    have hu : ContinuousOn (fun t => (T-t)⁻¹) (Icc (T-d) (T-a)) :=
      (continuousOn_const.sub continuousOn_id).inv₀ fun t h =>
        (show 0 < T-t by linarith only [h.2,ha]).ne'
    exact hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hx := integral_mono_ae hj (hc.add ht) (by
    filter_upwards [ae_restrict_mem (s := J) measurableSet_Ioc] with t hy
    have he : a ≤ T-t := by linarith only [hy.2]
    have hy' := trade hA hX (sub_pos.mp (ha.trans_le he)) (hn.trans
      (mul_le_mul_of_nonneg_right he (pow_nonneg (one_pos.trans (increasing_gt hA.1)).le n))) u
    rw [div_eq_inv_mul] at hy'
    exact hy')
  simp only [Pi.add_apply] at hx
  rw [integral_add hc ht,integral_const_mul,integral_const_mul] at hx
  rw [← log_mass ha hd T]
  exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hp (ae_of_all _ fun t => (clipped_pos _ _ _ _).le)
      (Eventually.of_forall h₁)) hb.le)
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi (ae_of_all _ (test_nn _ _ _))
      (Eventually.of_forall h₀)) hX.le))

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
