import FengWangKac.BoltzmannHSUdCollision

/-! # Choice of the angular window and the Hölder exponent -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Continuation

def window (h : ℝ) := h^((3:ℝ)/4)

def Small (h : ℝ) := h ∈ Ioc (0:ℝ) 1 ∧ 2*h ≤ window h ∧ 2*window h ≤ π/2

theorem ratio_eq (hh : 0 < h) : h/window h = h^((1:ℝ)/4) := by
  rw [window,show (1:ℝ)/4 = 1-3/4 by norm_num,Real.rpow_sub hh,Real.rpow_one]

theorem small_eventually : ∃ r > 0, ∀ h ∈ Ioc (0:ℝ) r, Small h := by
  have h₁ : Tendsto (fun h : ℝ => h^((3:ℝ)/4)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Continuous (fun h : ℝ => h^((3:ℝ)/4)) :=
      continuous_id'.rpow_const (fun _ => Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (3:ℝ)/4 ≠ 0)] using
      (hi.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
  have h₂ : Tendsto (fun h : ℝ => h^((1:ℝ)/4)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Continuous (fun h : ℝ => h^((1:ℝ)/4)) :=
      continuous_id'.rpow_const (fun _ => Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)] using
      (hi.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, Small h := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
      h₁.eventually (gt_mem_nhds (by positivity : (0:ℝ) < π/4)),
      h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with h hh h₃ h₄
    change window h < π/4 at h₃
    change h^((1:ℝ)/4) < 1/2 at h₄
    rw [← ratio_eq hh.1,div_lt_iff₀ (show 0 < window h from Real.rpow_pos_of_pos hh.1 _)] at h₄
    exact ⟨hh,by linarith,by linarith⟩
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp he

/-- Allow for the ratio of the upper and lower Gaussian exponents when
restricting the maximum to a velocity ball. -/
def regularity (ν₀ a A : ℝ) := min (1/4) (ν₀/(4*(1+32*A/a)))

theorem regularity_pos (hν : 0 < ν₀) (ha : 0 < a) (hA : 0 < A) :
    0 < regularity ν₀ a A := by
  unfold regularity
  positivity

theorem regularity_le (ha : 0 < a) (hA : 0 < A) (ν₀ : ℝ) :
    regularity ν₀ a A * (1 + 32*A/a) ≤ ν₀/4 := by
  have hu : regularity ν₀ a A ≤ ν₀/(4*(1+32*A/a)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hu
  linarith

theorem window_measure (hb : PowerAngles b β ν₀ (π/2) l D) (hh : Small h) :
    (l*2^(-1-ν₀)) * h^(-(3/4)*ν₀) ≤ (angleMeasure b).real (band (window h)) := by
  have hw := hh.1.1
  have hi : 0 < window h := Real.rpow_pos_of_pos hw _
  refine le_trans (le_of_eq ?_) (band_measure hb hi hh.2.2).2
  rw [Real.mul_rpow zero_le_two hi.le,
    show -1-ν₀ = -ν₀-1 by ring,Real.rpow_sub hi,Real.rpow_one]
  rw [show window h ^ (-ν₀) = h^(-(3/4)*ν₀) by
    rw [window,← Real.rpow_mul hw.le]; congr 1; ring]
  field_simp

theorem scale_comparison (ha : 0 < a) (hA : 0 < A) (hh : h ∈ Ioc 0 1)
    (ν₀ : ℝ) :
    let α := regularity ν₀ a A
    h^(2-ν₀/2) ≤ h^(-(3/4)*ν₀) * h^(α*(32*A/a)) * h^2 * h^α := by
  dsimp only
  rw [← Real.rpow_two,← Real.rpow_add hh.1,← Real.rpow_add hh.1,← Real.rpow_add hh.1]
  exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
    (by linarith only [regularity_le ha hA ν₀])

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
