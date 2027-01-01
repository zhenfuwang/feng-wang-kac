import FengWangKac.BoltzmannPeakSeriesLogIntegral

/-! # Growth faster than the enhanced logarithmic power -/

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

def slope (A : ℝ) := log (increasing A)/2

theorem slope_pos (ha : 0 < A) : 0 < slope A := half_pos (Real.log_pos (increasing_gt ha))

theorem partition (ha : 0 < A) (n : ℕ) :
    exp (-(slope A*n))*increasing A^n = exp (slope A*n) := by
  have hp := one_pos.trans (increasing_gt ha)
  rw [← Real.exp_log (show 0 < increasing A^n by positivity),← Real.exp_add,Real.log_pow]
  congr 1
  unfold slope
  ring

theorem enough_levels (hA : A ∈ Ioo (0:ℝ) 1) (hK : 0 < K) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ exp (-(slope A*n)) ≤ d ∧
      slope A/2*n ≤ log d-log (exp (-(slope A*n))) ∧
      (K*n)^(1-A) ≤ exp (-(slope A*n))*increasing A^n := by
  have hs := slope_pos hA.1
  have hl := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hl.eventually (eventually_ge_atTop (1/K)),
    hl.eventually (eventually_ge_atTop (2*K/(slope A)^2)),
    hl.eventually (eventually_ge_atTop (-2*log d/slope A)),
    hl.eventually (eventually_gt_atTop 0)] with n h₁ h₂ h₃ hn
  have he := (div_le_iff₀' hK).mp h₁
  have hv := (div_le_iff₀' (sq_pos_of_pos hs)).mp h₂
  have ht := (div_le_iff₀' hs).mp h₃
  refine ⟨hn,?_,?_,?_⟩
  · rw [← Real.exp_log hd,exp_le_exp]
    linarith only [ht,mul_nonneg hs.le hn.le]
  · rw [Real.log_exp]
    linarith only [ht]
  rw [partition hA.1]
  have hh := Real.pow_div_factorial_le_exp (slope A*n) (mul_pos hs hn).le 2
  norm_num [Nat.factorial] at hh
  refine ((Real.rpow_le_rpow_of_exponent_le he (by linarith only [hA.1] : 1-A ≤ 1)).trans_eq
    (Real.rpow_one _)).trans ?_
  linarith only [hh,mul_le_mul_of_nonneg_right hv hn.le]

theorem lower (hl : S.Limit φ u) (hA : A ∈ Ioo (0:ℝ) 1) (hK : 0 < K)
    (ht : s < T) (h : FiniteTest u A T) :
    ∀ᶠ n : ℕ in atTop,
      slope A/4*K^(1-A) ≤ accumulated u A s T n/(n:ℝ)^(2-A) := by
  obtain ⟨s₀,hs₀,hi⟩ := h
  have hs := slope_pos hA.1
  have hi' := hi.mono_set (Ioo_subset_Ioo (le_max_right s s₀) le_rfl)
  obtain ⟨d,hd,hh,he⟩ := tail_small hi' (max_lt ht hs₀.2) (show 0 < slope A/4/K by positivity)
  have hh' := max_le_iff.mp hh
  have hv : IntegrableOn (test A T u) (Ioc (T-d) T) := by
    rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hi.mono_set (Ioo_subset_Ioo hh'.2 le_rfl)
  filter_upwards [enough_levels hA hK hd] with n hn
  obtain ⟨hn,h₀,h₁,h₂⟩ := hn
  have h₃ := integrated hl hA (mul_pos hK hn) (exp_pos _) h₀ hh'.1 hv h₂
  have h₄ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hK).mp he).le hn.le
  have h₅ : slope A/4*n ≤ ((K*n)^(1-A))⁻¹ * accumulated u A s T n := by
    linarith only [h₁,h₃,h₄]
  rw [le_inv_mul_iff₀ (by positivity)] at h₅
  rw [le_div_iff₀ (by positivity),show 2-A = (1-A)+1 by ring,Real.rpow_add_one hn.ne']
  rw [Real.mul_rpow hK.le hn.le] at h₅
  exact le_trans (by apply le_of_eq; ring) h₅

theorem growth (hl : S.Limit φ u) (hA : A ∈ Ioo (0:ℝ) 1)
    (ht : s < T) (h : FiniteTest u A T) :
    Tendsto (fun n : ℕ => accumulated u A s T n/(n:ℝ)^(2-A)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  have hp := slope_pos hA.1
  obtain ⟨K,hK,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hA.2)).eventually
      (eventually_ge_atTop (M/(slope A/4))))).exists
  exact (lower hl hA hK ht h).mono fun _ hn =>
    ((div_le_iff₀' (by positivity : 0 < slope A/4)).mp hh).trans hn

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
