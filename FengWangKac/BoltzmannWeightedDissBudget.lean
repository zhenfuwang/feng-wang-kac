import FengWangKac.BoltzmannWeightedDissScheme
import FengWangKac.BoltzmannHSEabTime

/-! # A common locally integrable dissipation bound for every center and scale -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace PolynomialLimit

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
variable (j₀ : ℕ)

variable (S : Scheme b γ f)
def truncatedCost (φ : ℕ → ℕ) (n : ℕ) :=
  (Ioc (0:ℝ) n).indicator (fun t => ENNReal.ofReal (dissipation j₀ S (φ n) t))

def limitCost (φ : ℕ → ℕ) (t : ℝ) := liminf (fun n => truncatedCost j₀ S φ n t) atTop

theorem truncated_meas (φ : ℕ → ℕ) (n : ℕ) : Measurable (truncatedCost j₀ S φ n) := by
  classical
  have hc := ENNReal.continuous_ofReal.comp_continuousOn
    ((dissipation_continuous j₀ S (φ n) (Nat.cast_nonneg n)).mono Ioc_subset_Icc_self)
  have he := hc.measurable_piecewise (continuousOn_const (c := (0:ℝ≥0∞))) measurableSet_Ioc
  rw [show truncatedCost j₀ S φ n = (Ioc (0:ℝ) n).piecewise
      (ENNReal.ofReal ∘ dissipation j₀ S (φ n)) (fun _ => 0) by
    funext t
    by_cases h : t ∈ Ioc (0:ℝ) n <;> simp [piecewise,h,truncatedCost]]
  exact he

theorem limit_meas (φ : ℕ → ℕ) : Measurable (limitCost j₀ S φ) := by
  rw [show limitCost j₀ S φ = fun t => ⨆ n : ℕ, ⨅ i : ℕ, truncatedCost j₀ S φ (i+n) t from
    funext fun _ => liminf_eq_iSup_iInf_of_nat']
  exact Measurable.iSup (fun n => Measurable.iInf fun i => truncated_meas j₀ S φ (i+n))

theorem integral_cost (φ : ℕ → ℕ) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), (∫⁻ t in Ioc 0 T, limitCost j₀ S φ t) ≤ ENNReal.ofReal B := by
  obtain ⟨B,hB,h⟩ := integrated j₀ S hT
  refine ⟨B,hB,(lintegral_liminf_le (μ := volume.restrict (Ioc 0 T))
    (truncated_meas j₀ S φ)).trans
    (liminf_le_of_frequently_le (Frequently.of_forall fun n => ?_))⟩
  have hi : IntegrableOn (dissipation j₀ S (φ n)) (Ioc 0 T) :=
    ((dissipation_continuous j₀ S (φ n) hT).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] dissipation j₀ S (φ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact dissipation_nonneg j₀ S _ hr.1.le
  have hh := ENNReal.ofReal_le_ofReal (h (φ n))
  rw [intervalIntegral.integral_of_le hT,ofReal_integral_eq_lintegral_ofReal hi hn] at hh
  exact (lintegral_mono fun _ => indicator_le_self' (fun _ _ => zero_le _) _).trans hh

theorem finite_cost (φ : ℕ → ℕ) (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), limitCost j₀ S φ t ≠ ⊤ := by
  obtain ⟨B,_,hh⟩ := integral_cost j₀ S φ hT
  exact (ae_lt_top (limit_meas j₀ S φ) (hh.trans_lt ENNReal.ofReal_lt_top).ne).mono
    (fun _ ht => ht.ne)

theorem time_budget (φ : ℕ → ℕ) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), Expected (volume.restrict (Ioc 0 T))
      (fun t => (limitCost j₀ S φ t).toReal) B := by
  obtain ⟨B,hB,hh⟩ := integral_cost j₀ S φ hT
  refine ⟨B,hB,expected_extended (limit_meas j₀ S φ).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) hB.le ?_⟩
  exact (lintegral_mono fun t => ENNReal.ofReal_toReal_le).trans hh

theorem cost_frequently (ht : 0 < t) (hc : limitCost j₀ S φ t ≠ ⊤) :
    ∃ᶠ n in atTop, dissipation j₀ S (φ n) t ≤ 1+(limitCost j₀ S φ t).toReal := by
  have hz : limitCost j₀ S φ t < ENNReal.ofReal (1+(limitCost j₀ S φ t).toReal) := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hc]
    rw [add_comm]
    simpa using ENNReal.add_lt_add_left hc zero_lt_one
  have hh : ∃ᶠ n in atTop, truncatedCost j₀ S φ n t <
      ENNReal.ofReal (1+(limitCost j₀ S φ t).toReal) := frequently_lt_of_liminf_lt (h := hz)
  obtain ⟨N,hN⟩ := exists_nat_ge t
  refine (hh.and_eventually (eventually_ge_atTop N)).mono ?_
  rintro n ⟨hn,he⟩
  rw [truncatedCost,indicator_of_mem (show t ∈ Ioc (0:ℝ) n from
    ⟨ht,hN.trans (Nat.cast_le.mpr he)⟩)] at hn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn.le

end PolynomialLimit
end Continuation.Viscosity
end FengWangKac.Boltzmann
