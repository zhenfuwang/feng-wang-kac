import FengWangKac.BoltzmannHSEabLower

/-! # One integrable majorant for all centers and scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

namespace Scheme
variable (S : Scheme b γ f)

def truncatedCost (φ : ℕ → ℕ) (n : ℕ) :=
  (Ioc (0:ℝ) n).indicator (fun t => ENNReal.ofReal (S.dissipation (φ n) t))

def limitCost (φ : ℕ → ℕ) (t : ℝ) := liminf (fun n => S.truncatedCost φ n t) atTop

theorem truncated_meas (φ : ℕ → ℕ) (n : ℕ) : Measurable (S.truncatedCost φ n) := by
  classical
  have hc := ENNReal.continuous_ofReal.comp_continuousOn
    ((S.dissipation_continuous (Nat.cast_nonneg n) (φ n)).mono Ioc_subset_Icc_self)
  have he := hc.measurable_piecewise (continuousOn_const (c := (0:ℝ≥0∞))) measurableSet_Ioc
  rw [show S.truncatedCost φ n = (Ioc (0:ℝ) n).piecewise
      (ENNReal.ofReal ∘ S.dissipation (φ n)) (fun _ => 0) by
    funext t
    by_cases h : t ∈ Ioc (0:ℝ) n <;> simp [piecewise,h,truncatedCost]]
  exact he

theorem limit_meas (φ : ℕ → ℕ) : Measurable (S.limitCost φ) := by
  rw [show S.limitCost φ = fun t => ⨆ n : ℕ, ⨅ i : ℕ, S.truncatedCost φ (i+n) t from
    funext fun _ => liminf_eq_iSup_iInf_of_nat']
  exact Measurable.iSup (fun n => Measurable.iInf fun i => S.truncated_meas φ (i+n))

theorem integral_cost (φ : ℕ → ℕ) :
    (∫⁻ t, S.limitCost φ t) ≤ 2 * ENNReal.ofReal (Fisher.information f) := by
  refine (lintegral_liminf_le (μ := volume) (S.truncated_meas φ)).trans
    (liminf_le_of_frequently_le (Frequently.of_forall fun n => ?_))
  unfold truncatedCost
  rw [lintegral_indicator measurableSet_Ioc]
  exact le_add_self.trans (S.dissipation_integral (Nat.cast_nonneg n) (φ n))

theorem finite_cost (φ : ℕ → ℕ) :
    ∀ᵐ t ∂volume, S.limitCost φ t ≠ ⊤ :=
  (ae_lt_top (S.limit_meas φ) ((S.integral_cost φ).trans_lt (by finiteness)).ne).mono
    (fun _ ht => ht.ne)

theorem time_budget (φ : ℕ → ℕ) :
    Expected volume (fun t => (S.limitCost φ t).toReal) (2*Fisher.information f) := by
  have hf : 0 ≤ Fisher.information f :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  apply expected_extended (S.limit_meas φ).ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    (by positivity)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact (lintegral_mono fun t => ENNReal.ofReal_toReal_le).trans (S.integral_cost φ)

theorem cost_frequently (ht : 0 < t) (hc : S.limitCost φ t ≠ ⊤) :
    ∃ᶠ n in atTop, S.dissipation (φ n) t ≤ 1+(S.limitCost φ t).toReal := by
  have hz : S.limitCost φ t < ENNReal.ofReal (1+(S.limitCost φ t).toReal) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hc]
    rw [add_comm]
    simpa using ENNReal.add_lt_add_left hc zero_lt_one
  have hh : ∃ᶠ n in atTop, S.truncatedCost φ n t <
      ENNReal.ofReal (1+(S.limitCost φ t).toReal) := frequently_lt_of_liminf_lt (h := hz)
  obtain ⟨N,hN⟩ := exists_nat_ge t
  refine (hh.and_eventually (eventually_ge_atTop N)).mono ?_
  rintro n ⟨hn,he⟩
  rw [truncatedCost,indicator_of_mem (show t ∈ Ioc (0:ℝ) n from
    ⟨ht,hN.trans (Nat.cast_le.mpr he)⟩)] at hn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn.le

end Scheme

end FengWangKac.Boltzmann.Continuation.Viscosity
