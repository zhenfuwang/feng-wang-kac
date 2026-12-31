import FengWangKac.BoltzmannHSUahProduction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The entropy second derivative and its lower bound almost everywhere -/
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



variable {H J₁ U₁ V₁ Y Z₁ Y₀ Z₀ d₁ Φ Ψ : ℝ → ℝ} {r₀ : ℝ}

open Appendix.Regularized
variable {P₀ P₁ : Event → ℝ} {P₂ : Velocity → Prop} {seq : ℕ → Velocity → ℝ}

def entropyFunction (u : ℝ → Velocity → ℝ) (r : ℝ) := boltzmannEntropy (u r)

theorem first_derivative (H : S.Limit φ u) (ht : 0 < t) :
    deriv (entropyFunction u) t = -(production b γ (u t)).toReal :=
  ((StrongLimit.entropy_derivative H ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv

theorem second_derivative (H : S.Limit φ u) (hT : 0 < T) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
      HasDerivAt (deriv (entropyFunction u)) (entropySecond b γ (u t)) t := by
  have hi : IntervalIntegrable (fun r => entropySecond b γ (u r)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (second_integrable H le_rfl hT.le)
  have ha := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le hT.le] at ha
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ha] with t ht hd
  have hh := (hd (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hT.le)).sub_const
    (production b γ (u 0)).toReal
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht.1] with r hr
  rw [first_derivative H hr,intervalIntegral.integral_of_le (le_of_lt hr),
    ← second_balance H le_rfl (le_of_lt hr)]
  ring

theorem all_second_derivative (H : S.Limit φ u) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      HasDerivAt (deriv (entropyFunction u)) (entropySecond b γ (u t)) t := by
  have hp (n : ℕ) := (ae_restrict_iff' measurableSet_Ioo).mp
    (second_derivative H (show 0 < (n:ℝ)+1 by positivity))
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hp] with t ht ht'
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ht n ⟨ht',by linarith⟩

theorem mixed_bound_ae (H : S.Limit φ u) (hT : 0 ≤ T) :
    ∃ R > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      |mixedVariation b γ (u t)| ≤ √(1+rowEnergy b γ (u t)) * R := by
  obtain ⟨R,hR,h⟩ := limit_charge S hT
  refine ⟨R,hR,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(score_interval H le_rfl hT).prod_right_ae]
    with t ht hi
  have he := drift_control H ht.1.le hi (h H t (Ioc_subset_Icc_self ht))
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans he.le

theorem second_lower (H : S.Limit φ u) (hT : 0 ≤ T) :
    ∃ C > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      rowEnergy b γ (u t) / 2 - C ≤ entropySecond b γ (u t) := by
  obtain ⟨R,_,he⟩ := mixed_bound_ae H hT
  refine ⟨1+R^2,by positivity,?_⟩
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t ht h₀
  have hp := rowEnergy_nonneg (H.density _ h₀.1.le) b γ
  have hh := Real.sq_sqrt (show 0 ≤ 1+rowEnergy b γ (u t) by positivity)
  unfold entropySecond
  linarith only [hh,sq_nonneg (√(1+rowEnergy b γ (u t)) - R),sq_nonneg R,
    (neg_le_abs _).trans ht]

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
