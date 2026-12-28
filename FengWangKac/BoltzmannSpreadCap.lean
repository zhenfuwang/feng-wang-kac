import FengWangKac.BoltzmannSpreadTime

/-! # Quadratic lower barriers at a negative spatial minimum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

def cap (R : ℝ) (v : Velocity) := max (1 - ‖v‖^2/R^2) 0

theorem cap_continuous (R : ℝ) : Continuous (cap R) := by
  unfold cap
  fun_prop

theorem cap_nonneg (R : ℝ) (v : Velocity) : 0 ≤ cap R v := le_max_right _ _

theorem cap_le (R : ℝ) (v : Velocity) : cap R v ≤ 1 :=
  max_le (sub_le_self _ (by positivity)) zero_le_one

theorem cap_eq (hR : 0 < R) (hv : ‖v‖ ≤ R) :
    cap R v = 1 - ‖v‖^2/R^2 :=
  max_eq_left (sub_nonneg.mpr ((div_le_one (by positivity : 0 < R^2)).mpr
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)))

theorem cap_zero (hR : 0 < R) (hv : R ≤ ‖v‖) : cap R v = 0 :=
  max_eq_right (sub_nonpos.mpr ((one_le_div (by positivity : 0 < R^2)).mpr
    (pow_le_pow_left₀ hR.le hv 2)))

theorem cap_minimum (hf : PositiveDensity f) (hR : 1 ≤ R) (hd : 0 ≤ d)
    (hv : f v - d*cap R v < 0)
    (hm : ∀ w, f v - d*cap R v ≤ f w - d*cap R w) :
    ‖v‖ < R ∧ Touch f v d := by
  have hr : 0 < R := by linarith
  have hh : ‖v‖ < R := by
    by_contra! he
    rw [cap_zero hr he,mul_zero,sub_zero] at hv
    exact hv.not_ge (hf.pos v).le
  refine ⟨hh,(sub_neg.mp hv).le.trans (mul_le_of_le_one_right hd (cap_le _ _)),fun z => ?_⟩
  have hi (w : Velocity) : f v - d*(1-‖v‖^2/R^2) ≤ f w - d*(1-‖w‖^2/R^2) := by
    rw [← cap_eq hr hh.le]
    exact (hm w).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hd) _)
  have he : ‖v+z‖^2+‖v-z‖^2 = 2*‖v‖^2+2*‖z‖^2 := by
    rw [norm_add_sq_real,norm_sub_sq_real]
    ring
  have hb : ‖z‖^2/R^2 ≤ ‖z‖^2 := div_le_self (sq_nonneg _) (one_le_pow₀ hR)
  have he' : d*(‖v+z‖^2/R^2 + ‖v-z‖^2/R^2) = d*(2*(‖v‖^2/R^2)+2*(‖z‖^2/R^2)) := by
    rw [← add_div,he]
    ring
  linarith only [hi (v+z),hi (v-z),he',
    mul_le_mul_of_nonneg_left hb hd]

theorem left_minimum (ht : s < t) (hs : t ≤ T) (hd : HasDerivAt H L t)
    (hm : ∀ r ∈ Icc s T, H t ≤ H r) : L ≤ 0 := by
  have hr : Ico s t ⊆ Icc s T := fun _ h => ⟨h.1,h.2.le.trans hs⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico s t by simp)).mp
    hd.hasDerivWithinAt
  rw [nhdsWithin_Ico_eq_nhdsLT ht] at hh
  apply le_of_tendsto hh
  filter_upwards [Ico_mem_nhdsLT ht] with r h
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm r (hr h))) (sub_nonpos.mpr h.2.le)

end Spread

end FengWangKac.Boltzmann
