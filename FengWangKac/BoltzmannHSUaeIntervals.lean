import FengWangKac.BoltzmannHSUadCurvature

/-! # Integrating the temporal energy bound up to both endpoints -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



def integratedCost (R T : ℝ) := 4 * (4*R + T*(4*R^2+1))

theorem integratedCost_pos (hR : 0 < R) (hT : 0 < T) : 0 < integratedCost R T := by
  unfold integratedCost
  positivity

theorem interval_expected {F : ℝ → ℝ} (hF : ∀ t ∈ Ioo (0:ℝ) T, 0 ≤ F t) (hK : 0 ≤ K)
    (h : ∀ s t, 0 < s → s ≤ t → t < T → Expected (volume.restrict (Ioc s t)) F K) :
    Expected (volume.restrict (Ioo 0 T)) F K := by
  obtain ⟨x,_,hx,h₀⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let U (n : ℕ) := Ioc (x n) (T-x n)
  have hU (n) : U n ⊆ Ioo 0 T := fun t ht =>
    ⟨(hx n).trans ht.1,ht.2.trans_lt (sub_lt_self T (hx n))⟩
  have hm (n) : MeasurableSet (U n) := measurableSet_Ioc
  have he (n) : Expected (volume.restrict (U n)) F K := by
    by_cases hs : x n ≤ T - x n
    · exact h _ _ (hx n) hs (sub_lt_self T (hx n))
    have hh : U n = ∅ := Ioc_eq_empty_of_le (le_of_not_ge hs)
    rw [hh,Measure.restrict_empty]
    exact ⟨integrable_zero_measure,by simpa using hK⟩
  refine expected_limit (V := fun n => (U n).indicator F) (fun n => ?_) (fun n t => ?_) ?_
  · refine ⟨?_,?_⟩
    · exact ((integrable_indicator_iff (hm n)).mpr (he n).integrable).mono_measure
        Measure.restrict_le_self
    rw [setIntegral_indicator (hm n),inter_eq_self_of_subset_right (hU n)]
    exact (he n).le
  · exact indicator_nonneg (fun _ ht => hF _ (hU n ht)) _
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h₀.eventually (gt_mem_nhds ht.1),
    h₀.eventually (gt_mem_nhds (sub_pos.mpr ht.2))] with n h₁ h₂
  exact (indicator_of_mem (show t ∈ U n from ⟨h₁,by linarith⟩) F).symm

namespace Motion
variable (H : Motion b γ u g T δ K R)
include H

theorem compact_energy (hs : 0 < s) (hst : s ≤ t) (ht : t < T) :
    Expected (volume.restrict (Ioc s t)) (timeEnergy b γ u g δ) (integratedCost R T) := by
  let F := timeEnergy b γ u g δ
  let D := entropyRate b γ u g δ
  let G (r : ℝ) := (1-δ) * F r + interaction b γ u g δ r
  have hI : Icc s t ⊆ Ioo 0 T := fun _ hr => ⟨hs.trans_le hr.1,hr.2.trans_lt ht⟩
  have hI' := Ioo_subset_Icc_self.trans hI
  have hF : ContinuousOn F (Icc s t) := H.timeEnergy_continuous.mono hI
  have hD (r) (hr : r ∈ Icc s t) : HasDerivAt D (G r) r := H.entropyRate_deriv (hI hr)
  have hC : ContinuousOn D (Icc s t) := fun r hr => (hD r hr).continuousAt.continuousWithinAt
  have hi : IntegrableOn F (Ioc s t) :=
    (hF.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hp : IntegrableOn (fun r => F r/4 - (4*R^2+1)) (Icc s t) :=
    ((hF.div_const _).sub continuousOn_const).integrableOn_Icc
  have hh := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst hC
    (fun x hx => (H.entropyRate_deriv (hI' hx)).hasDerivWithinAt)
    hp (fun x hx => H.entropyRate_lower (hI' hx))
  rw [intervalIntegral.integral_of_le hst,
    integral_sub (hi.div_const _) (integrableOn_const measure_Ioc_lt_top.ne),integral_div,
    setIntegral_const,Real.volume_real_Ioc_of_le hst,smul_eq_mul] at hh
  have h₁ : -D s ≤ 2*R :=
    (neg_le_abs _).trans (H.entropyRate_bound (hI (left_mem_Icc.mpr hst)))
  have h₂ : D t ≤ 2*R :=
    (le_abs_self _).trans (H.entropyRate_bound (hI (right_mem_Icc.mpr hst)))
  have h₃ := mul_le_mul_of_nonneg_right (show t-s ≤ T by linarith)
    (by positivity : 0 ≤ 4*R^2+1)
  refine ⟨hi,?_⟩
  change (∫ r in Ioc s t, F r) ≤ _
  unfold integratedCost
  linarith only [h₁,h₂,h₃,hh]

theorem integrated :
    Expected (volume.restrict (Ioo 0 T)) (timeEnergy b γ u g δ) (integratedCost R T) :=
  interval_expected (fun _ ht => integral_nonneg (rate_nonneg (H.positive' ht) _))
    (integratedCost_pos H.budget H.time).le (fun _ _ hs hst ht => H.compact_energy hs hst ht)

end Motion

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
