import FengWangKac.BoltzmannWeightedRieszSlice

/-! # An integrable time function independent of weight, center and interpolation exponent -/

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
namespace WeightedPotentials

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}
variable {j₀ : ℕ} {X₀ Y₀ μ θ σ χ P₀ D₀ : ℝ}
variable {F G : Velocity → ℝ} {x₀ : Velocity}
variable {d₀ : ℝ → ℝ}

def bill (S : Scheme b γ f) (φ : ℕ → ℕ) (t : ℝ) := 2 + (S.limitCost φ t).toReal

theorem bill_meas (S : Scheme b γ f) (φ : ℕ → ℕ) : Measurable (bill S φ) :=
  measurable_const.add (S.limit_meas φ).ennreal_toReal

theorem bill_ge (S : Scheme b γ f) (φ : ℕ → ℕ) (t : ℝ) : 1 ≤ bill S φ t :=
  le_add_of_le_of_nonneg one_le_two ENNReal.toReal_nonneg

theorem budget (S : Scheme b γ f) (φ : ℕ → ℕ) (hT : 0 ≤ T) :
    Expected (volume.restrict (Ioc 0 T)) (bill S φ)
      (2*T+2*Fisher.information f) := by
  have hd := S.time_budget φ
  have hi : Expected (volume.restrict (Ioc 0 T)) (fun _ => (2:ℝ)) (2*T) := by
    refine ⟨integrableOn_const measure_Ioc_lt_top.ne,?_⟩
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hT,sub_zero,smul_eq_mul,mul_comm]
  exact hi.add ⟨hd.integrable.integrableOn,(integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hd.integrable).trans hd.le⟩

theorem joint (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (T : ℝ) (j : ℕ) (hσ : 0 < σ) (he : σ < ν₀) :
    ∃ K > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ x,
      Expected volume (potentials j σ (u t) (canonical (u t)) x)
        (bill S φ t ^ (σ/ν₀) * K) := by
  obtain ⟨k,hk⟩ := order j ((div_lt_one hb.exponent.1).mpr he)
  obtain ⟨M,hM,hm⟩ := PolynomialLimit.fisher (j+k) hl T
  obtain ⟨K,hK,hh⟩ := inverse_limit hl (j+k) T
  obtain ⟨R,hR,hr⟩ := S.riesz hb hu
  refine ⟨K+M+2*2^22*R,by positivity,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (S.finite_cost φ)]
    with t ht hc
  intro x
  have ht' := Ioc_subset_Icc_self ht
  have hd := hl.density t ht'.1
  refine pair_estimate hb.exponent.1 hσ he (bill_ge S φ t) hk hd.measurable hd.nonneg
    (hl.canonical_slice ht'.1).measurable (hh t ht' x) (hm t ht') ?_ ?_
  all_goals
    have hx := bracket_pos x
    have hy := zero_lt_one.trans_le (bill_ge S φ t)
    have hf := S.cost_frequently ht.1 hc
    have ha (n) := hr (φ n) t ht'.1 (bracket x) (bracket_ge_one x) x (norm_le_bracket _)
    have hb' (n : ℕ) (hn : S.dissipation (φ n) t ≤ 1+(S.limitCost φ t).toReal) :
        R*bracket x^22*(1+S.dissipation (φ n) t) ≤ R*bracket x^22*bill S φ t := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold bill
      linarith only [hn]
  · exact hl.gradient_weight ht'.1 (hl.canonical_slice ht'.1) (by positivity)
      (hf.mono fun n hn => (ha n).1.trans (hb' n hn))
  exact hl.mass_weight ht'.1 (fun n => (ha n).2.integrable)
    (hf.mono fun n hn => (ha n).2.trans (hb' n hn))

end WeightedPotentials
end Continuation.Viscosity
end FengWangKac.Boltzmann
