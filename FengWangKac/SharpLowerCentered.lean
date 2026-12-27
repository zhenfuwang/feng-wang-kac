import FengWangKac.SharpLowerOffGap

/-! # Vanishing of the centered pair source in the joint limit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}

theorem uniform_center (hk : Test K) :
    ∃ B ≥ (1:ℝ), ∀ (μ : Measure Velocity) [IsProbabilityMeasure μ], ∀ z,
      center μ K z ^ 2 ≤ B := by
  obtain ⟨C,hC⟩ := hk.bound
  refine ⟨1 + (4*C)^2,le_add_of_nonneg_right (sq_nonneg _),?_⟩
  intro μ _ z
  have hm (x) : |rowMean μ K x| ≤ C :=
    abs_integral_le_integral_abs.trans ((integral_mono ((row hk x).integ μ).abs
      (integrable_const C) (fun _ => hC _)).trans_eq (by simp))
  have hg : |∫ w, K w ∂μ.prod μ| ≤ C :=
    abs_integral_le_integral_abs.trans ((integral_mono (hk.integ (μ.prod μ)).abs
      (integrable_const C) hC).trans_eq (by simp))
  have hb : |center μ K z| ≤ 4*C := by
    rw [Rosenthal.center,abs_le]
    constructor <;> linarith only [abs_le.mp hg,abs_le.mp (hC z),abs_le.mp (hm z.1),
      abs_le.mp (hm z.2)]
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (le_add_of_nonneg_left zero_le_one)

theorem large_order (hp : 1 < p) : ∃ r : ℕ, 2 ≤ r ∧ p⁻¹ + (r:ℝ)⁻¹ ≤ 1 := by
  obtain ⟨r,hr,hh⟩ := choose_order hp
  refine ⟨r+2,by omega,le_trans (add_le_add le_rfl (inv_anti₀ ?_ ?_)) hh⟩
  · positivity
  · simp

def Control.measure (h : Control l L D p M J u) (s : Sample u) : ProbabilityMeasure Velocity :=
  (h.bounds s).profile.toPositiveDensity.law

theorem Control.centered (h : Control l L D p M J u) (hk : Test K)
    (hs : ∀ x y, K (x,y) = K (y,x)) :
    Tendsto (fun s => s.error (center (h.measure s : Measure Velocity) K)) (origin u) (𝓝 0) := by
  obtain ⟨r,hr,hr'⟩ := large_order h.window.exponent
  obtain ⟨B,hB,hb⟩ := uniform_center hk
  have ht := ((h.entropy.const_mul (2:ℝ)).sqrt).mul_const (√((M+2)*(1+offScale r B)))
  rw [mul_zero,sqrt_zero,zero_mul] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs'
  let μ := (h.measure s : Measure Velocity)
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt ((h.bounds s).center_bound s.size h.window.exponent hr hr'
    (center_test hk μ) (center_symm hs μ) (center_zero hk μ) hB (hb μ)) hs'

end FengWangKac.Sharp.Lower
