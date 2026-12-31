import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import FengWangKac.BoltzmannHSEadCover

/-! # Backward differentiation of local time budgets -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap Fisher.LocalCap.Nested.Endpoint
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

def Backward (q : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ K > q t, ∀ᶠ s in 𝓝[<] t, (∫ a in Ioc s t, q a) ≤ K*(t-s)

theorem backward_of_derivative {q : ℝ → ℝ}
    (hd : HasDerivAt (fun s => ∫ a in t..s, q a) (q t) t) :
    Backward q t := by
  intro K hK
  have hx := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin,hx.eventually (gt_mem_nhds hK)] with s hs hh
  have hp : s < t := hs
  have h₀ := sub_pos.mpr hp
  change slope (fun s => ∫ a in t..s, q a) t s < K at hh
  rw [slope_def_field,intervalIntegral.integral_same,sub_zero,
    intervalIntegral.integral_of_ge hp.le,← neg_sub t s,neg_div_neg_eq,
    div_lt_iff₀ h₀] at hh
  exact hh.le

theorem backward_ae {q : ℝ → ℝ} (hT : 0 ≤ T) (hi : IntegrableOn q (Ioc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), Backward q t := by
  have he := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae he.ae_hasDerivAt_integral] with t ht hd
  have ht' : t ∈ Set.uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioc_subset_Icc_self ht
  exact backward_of_derivative (hd ht' t ht')

theorem tail_backward (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hm : 1 ≤ m) (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ n, Backward (tail m (2+ν₀) u n) t :=
  ae_all_iff.mpr fun n => backward_ae hT (tail_int h hb hu hm hT n)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
