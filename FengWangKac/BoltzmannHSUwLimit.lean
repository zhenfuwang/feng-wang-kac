import FengWangKac.BoltzmannHSUwSplit

/-! # Asymptotic exponential concentration of bounded canonical pair sums -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology
namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Sharp Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r n : ℕ} {f g : α → ℝ}
  {w v z a b c d s t B C D K R M : ℝ}
def rescaled (r : ℕ) (A B D u : ℝ) :=
  4^(2*r) * (leading r * (leading r * A^r + lower r*u*B) +
    lower r*u * (momentScale r * (B + u*D)))

theorem scale_formula (r : ℕ) {A : ℝ} (hn : 0 < s) :
    (s⁻¹)^(2*r) * rawBound r s A B D = rescaled r A B D (s/s^r) := by
  rw [rawBound,rescaled,mul_pow s A,mul_comm 2 r,pow_mul,inv_pow]
  field_simp

theorem ratio_zero (hr : 2 ≤ r) :
    Tendsto (fun m : ℕ => (m:ℝ)/(m:ℝ)^r) atTop (𝓝 0) := by
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := (tendsto_pow_atTop (n := r-1) (by omega)).comp hh
  refine hp.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  change ((m:ℝ)^(r-1))⁻¹ = (m:ℝ)/(m:ℝ)^r
  rw [show (m:ℝ)^r = (m:ℝ)^(r-1)*m by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]]
  field_simp

theorem raw_limit (hr : 2 ≤ r) (A B D : ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)⁻¹^(2*r) * rawBound r m A B D)
      atTop (𝓝 (4^(2*r) * (leading r)^2 * A^r)) := by
  have hc : Continuous (rescaled r A B D) := by unfold rescaled; fun_prop
  have he : rescaled r A B D 0 = 4^(2*r) * (leading r)^2 * A^r := by
    unfold rescaled
    ring
  rw [← he]
  refine ((hc.tendsto 0).comp (ratio_zero hr)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (scale_formula r (Nat.cast_pos.mpr hm)).symm

def normalized (H : α × α → ℝ) (X : Fin m → α) :=
  (m:ℝ)⁻¹ * offDiagonal H X

theorem normalized_test (h : Test H) : Test (normalized (m := m) H) :=
  (Test.const _).mul (offDiagonal_test h)

theorem normalized_bound (hm : 0 < m) (hr : 0 < r) (h : Test H)
    (hs : ∀ x y, H (x,y) = H (y,x)) (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0) :
    (∫ X, |normalized H X| ^ (2*r) ∂law μ m) ≤
      (m:ℝ)⁻¹^(2*r) * rawBound r m (variance μ H) (rowMoment μ H r) (fullMoment μ H r) := by
  simp_rw [normalized,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (m:ℝ)⁻¹ by positivity),
    mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (raw hm hr h hs h₀) (by positivity)

def factor := 4 * exp 8

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem limit_formula (r : ℕ) (A : ℝ) :
    4^(2*r) * (leading r)^2 * (A^2)^r = (factor * r * A)^(2*r) := by
  rw [leading,factor]
  simp only [mul_pow,← pow_mul]
  rw [Nat.mul_comm r 2]
  ring

theorem bounded_moments (hr : 2 ≤ r) (h : Test H)
    (hs : ∀ x y, H (x,y) = H (y,x)) (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0)
    (ha : variance μ H < R^2) :
    ∀ᶠ m in atTop, (∫ X, |normalized H X| ^ (2*r) ∂law μ m) ≤ (factor * r * R)^(2*r) := by
  have he : 4^(2*r) * (leading r)^2 * (variance μ H)^r < (factor * r * R)^(2*r) := by
    rw [← limit_formula]
    have hl : 0 < leading r := by
      have : 0 < r := by omega
      unfold leading
      positivity
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha (variance_nonneg _ _) (by omega))
      (by positivity)
  filter_upwards [eventually_gt_atTop 0,(raw_limit hr (variance μ H)
    (rowMoment μ H r) (fullMoment μ H r)).eventually (gt_mem_nhds he)] with m hm he'
  exact (normalized_bound hm (by omega : 0 < r) h hs h₀).trans he'.le

end FengWangKac.Boltzmann.Continuation.Fluctuation
