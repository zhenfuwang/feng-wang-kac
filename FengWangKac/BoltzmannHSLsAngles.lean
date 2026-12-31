import FengWangKac.BoltzmannHSLsSmall
import FengWangKac.BoltzmannHSUtStrong

/-! # The exact angular modulus at the first-moment endpoint -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus

def angularConstant (D ν : ℝ) := D / (1-ν) + D / ν

theorem angularConstant_pos (hD : 0 < D) (hν : ν₀ ∈ Ioo (0:ℝ) 1) :
    0 < angularConstant D ν₀ :=
  add_pos (div_pos hD (sub_pos.mpr hν.2)) (div_pos hD hν.1)

def major (r ν : ℝ) (s : ℝ) :=
  (Ioc 0 r).indicator (fun x => x ^ (-ν)) s +
    (Ioi r).indicator (fun x => r * x ^ (-1-ν)) s

theorem major_integral (hr : 0 < r) (hν : ν₀ ∈ Ioo (0:ℝ) 1) :
    Integrable (major r ν₀) ∧
      (∫ s, major r ν₀ s) = (1/(1-ν₀)+1/ν₀)*r^(1-ν₀) := by
  have h₁ : -1 < -ν₀ := by linarith only [hν.2]
  have h₂ : -1-ν₀ < -1 := by linarith only [hν.1]
  have hi : IntegrableOn (fun x : ℝ => x ^ (-ν₀)) (Ioc 0 r) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr h₁
  have hj : IntegrableOn (fun x : ℝ => r * x ^ (-1-ν₀)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt h₂ hr).const_mul r
  have ha := hi.integrable_indicator measurableSet_Ioc
  have hb := hj.integrable_indicator measurableSet_Ioi
  refine ⟨ha.add hb,?_⟩
  unfold major
  rw [integral_add ha hb,integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioi,integral_const_mul,
    ← intervalIntegral.integral_of_le hr.le,integral_rpow (Or.inl h₁),
    integral_Ioi_rpow_of_lt h₂ hr,show -ν₀+1 = 1-ν₀ by ring,
    show -1-ν₀+1 = -ν₀ by ring,Real.zero_rpow (sub_pos.mpr hν.2).ne']
  have he : r * r ^ (-ν₀) = r ^ (1-ν₀) := by
    rw [sub_eq_add_neg,Real.rpow_add hr,Real.rpow_one]
  rw [neg_div_neg_eq,← mul_div_assoc,he]
  ring

theorem major_nonneg (hr : 0 < r) (s ν : ℝ) : 0 ≤ major r ν s := by
  apply add_nonneg
  · by_cases hs : s ∈ Ioc (0:ℝ) r
    · rw [Set.indicator_of_mem hs]
      exact Real.rpow_nonneg hs.1.le _
    rw [Set.indicator_of_notMem hs]
  · by_cases hs : s ∈ Ioi r
    · rw [Set.indicator_of_mem hs]
      exact mul_nonneg hr.le (Real.rpow_nonneg (hr.le.trans (le_of_lt hs)) _)
    rw [Set.indicator_of_notMem hs]

theorem major_eq (hs : 0 < s) (r ν : ℝ) :
    s^(-1-ν) * min s r = major r ν s := by
  unfold major
  rcases le_or_gt s r with h|h
  · rw [Set.indicator_of_mem (show s ∈ Ioc 0 r from ⟨hs,h⟩),
      Set.indicator_of_notMem (show s ∉ Ioi r from not_lt.mpr h),min_eq_left h,add_zero,
      ← Real.rpow_add_one hs.ne',show -1-ν+1 = -ν by ring]
  rw [Set.indicator_of_notMem (show s ∉ Ioc 0 r from fun he => h.not_ge he.2),
    Set.indicator_of_mem (mem_Ioi.mpr h),min_eq_right h.le,zero_add,mul_comm]

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
