import FengWangKac.BoltzmannHSEaoIntegral

/-! # A lower mass bound on the reserved angular band -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

def bandFloor (l ν₀ : ℝ) := l*(2:ℝ)^(-1-ν₀)

theorem bandFloor_pos (hl : 0 < l) (ν₀ : ℝ) : 0 < bandFloor l ν₀ := by
  unfold bandFloor
  positivity

theorem band_eq (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 < s) (hu : 2*s ≤ 1) (e : Direction) :
    (∫ σ, ribbon b e s σ ∂surface) = ∫ t in Ioc s (2*s), β t := by
  let E := Ioc s (2*s)
  have he : E ⊆ Ioc 0 (π/2) := Ioc_subset_Ioc hs.le (by linarith [two_le_pi])
  let q := E.indicator (fun _ => (1:ℝ))
  have hq : Measurable q := measurable_const.indicator measurableSet_Ioc
  refine Eq.trans ?_ ((bend_formula hb e hq).trans ?_)
  · apply integral_congr_ae
    filter_upwards with σ
    by_cases h : bend e σ ∈ E
    · rw [ribbon,if_pos h,show q (bend e σ) = 1 from indicator_of_mem h _,mul_one]
    rw [ribbon,if_neg h,show q (bend e σ) = 0 from indicator_of_notMem h _,mul_zero]
  have hh : (fun t => β t*q t) = E.indicator β := by
    funext t
    by_cases h : t ∈ E <;> simp [q,h]
  rw [hh,integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset he]

theorem band_lower (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 < s) (hu : 2*s ≤ 1) (e : Direction) :
    bandFloor l ν₀ * s^(-ν₀) ≤ ∫ σ, ribbon b e s σ ∂surface := by
  rw [band_eq hb hs hu e]
  let E := Ioc s (2*s)
  have he : E ⊆ Ioc 0 (π/2) := Ioc_subset_Ioc hs.le (by linarith [two_le_pi])
  have hp := hb.exponent.1
  have ht : -1-ν₀ < -1 := by linarith
  have hi : IntegrableOn β E := by
    have hc : IntegrableOn (fun t : ℝ => t^(-1-ν₀)) E :=
      (integrableOn_Ioi_rpow_of_lt ht hs).mono_set Ioc_subset_Ioi_self
    refine (hc.const_mul D).mono' hb.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hh
    have hz := (mul_pos hb.lower_pos (Real.rpow_pos_of_pos (he hh).1 _)).trans_le (hb.lower _ (he hh))
    exact (Real.norm_of_nonneg hz.le).trans_le (hb.upper _ (he hh))
  let m := l*(2*s)^(-1-ν₀)
  have h₀ : IntegrableOn (fun _ => m) E := integrableOn_const measure_Ioc_lt_top.ne
  refine le_trans ?_ (setIntegral_mono_on h₀ hi measurableSet_Ioc (fun t h => ?_))
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith : s ≤ 2*s)]
    unfold m bandFloor
    rw [Real.mul_rpow (by norm_num) hs.le,sub_eq_add_neg (-1:ℝ),Real.rpow_add hs,
      Real.rpow_neg_one]
    exact le_of_eq (by field_simp; ring)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (he h).1 h.2
    (by linarith : -1-ν₀ ≤ 0)) hb.lower_pos.le).trans (hb.lower _ (he h))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
