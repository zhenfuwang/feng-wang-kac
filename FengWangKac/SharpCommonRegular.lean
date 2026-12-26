import FengWangKac.SharpCommonTime
import FengWangKac.SharpCommonJensen
import FengWangKac.SharpCommonProductGrowth

/-!
# Smooth first marginals and contraction of every derivative cost

All derivatives and their continuity are proved for the original
weak evolution begun at the smoothed product. The estimate allows the
sum density as denominator, so positivity of the marginal is unnecessary.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Common
open HigherBernstein

variable {n : ℕ} {l L G H : ℝ} {P : ℝ → Configuration n → ℝ}

theorem Datum.initial (d : Datum G H) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L d.ref) (hn : 1 ≤ n) :
    RegularInitial (tensorDensity (N := n) d.ref) := by
  have hs := product_smooth (n := n) d.smooth
  refine ⟨vary_smooth hs,fun I => (joint_smooth hs I).continuous,fun I => ?_⟩
  obtain ⟨A,_,ha⟩ := d.product_growth hn I
  refine major_of_exp hl hL hf d.smooth.continuous A fun V => ?_
  have hp := tensorDensity_pos d.positive V
  have hu := ha V
  rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hu

theorem Datum.cost_input (d : Datum G H) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L d.ref) (hn : 1 ≤ n) (I : Word) {r : ℝ} (hr : 0 < r) :
    RadialInput (fun V : Configuration n =>
      |joint I (tensorDensity d.ref) V / tensorDensity d.ref V|^r * tensorDensity d.ref V) := by
  have hs := product_smooth (n := n) d.smooth
  have hp := tensorDensity_pos (N := n) d.positive
  apply (d.cost_major hl hL hf hn I hr).input
  · exact (((joint_smooth hs I).continuous.div hs.continuous (fun V => (hp V).ne')).abs.rpow_const
      (fun _ => Or.inr hr.le)).mul hs.continuous
  exact fun V => mul_nonneg (by positivity) (hp V).le

theorem Datum.first_regular (d : Datum G H) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L d.ref) (hn : 1 ≤ n)
    (hP : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity d.ref) :
    ∃ g, FirstRegular hn P g ∧ ∀ t, 0 ≤ t →
      ∀ s : Velocity → ℝ, Continuous s → (∀ v, 0 < s v) → (∀ v, g t v ≤ s v) →
      ∀ I : Word, ∀ r : ℝ, 1 < r →
      Integrable (fun v => |partialD I (g t) v/s v|^r * s v) ∧
      (∫ v, |partialD I (g t) v/s v|^r * s v) ≤
        ∫ V : Configuration n, |joint I (tensorDensity d.ref) V / tensorDensity d.ref V|^r *
          tensorDensity d.ref V := by
  have hp := tensorDensity_pos (N := n) d.positive
  obtain ⟨g,hg,hj⟩ := (d.initial hl hL hf hn).firstRegular hn hP h₀ fun V => (hp V).le
  refine ⟨g,hg,?_⟩
  intro t ht s hs hs' hsg I r hr
  have h := hj [] t ht
  rw [joint_nil,HigherBernstein.nil] at h
  exact (hj I t ht).power_estimate h hr hp hs' hsg hs
    (d.cost_input hl hL hf hn I (zero_lt_one.trans hr))

end FengWangKac.Sharp.Common
