import FengWangKac.SharpSmoothProductInput
import FengWangKac.SharpSmoothProductMoment
import FengWangKac.SharpSmoothRadius

/-!
# Initial product estimate for the stability argument

This proves the initial-time part of the power bound on F/P - 1.
The only restriction on the scale is N h² ≤ 1, hence the constant is
independent of the choice of auxiliary exponent.
-/

noncomputable section
open Real MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {l L G H h r η : ℝ}

theorem sqrt_budget (hN : 0 < N) (hs : (N:ℝ) * h^2 ≤ 1) :
    √(N:ℝ) * h^2 ≤ 1 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have he : √(N:ℝ) ≤ (N:ℝ) := Real.sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg _,by nlinarith only [hn]⟩
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg h)).trans hs

theorem smooth_product_moment (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hr : 0 < r) :
    ∃ C > (0:ℝ), ∀ {N : ℕ} {f : Velocity → ℝ} {h : ℝ}, 0 < N →
      GaussianProfile l L f → Differentiable ℝ f → FluxBounds f G H →
      0 < h → h ≤ 1 → (N:ℝ) * h^2 ≤ 1 →
      Integrable (fun V : Configuration N => |tensorDensity f V / tensorDensity (smooth h f) V - 1| ^ r *
        tensorDensity (smooth h f) V) ∧
      (∫ V : Configuration N, |tensorDensity f V / tensorDensity (smooth h f) V - 1| ^ r *
        tensorDensity (smooth h f) V) ≤ (C * (√(N:ℝ) * h^2)) ^ r := by
  obtain ⟨m,hm⟩ := exists_nat_gt r
  have hm' : 0 < m := by exact_mod_cast hr.trans hm
  have hp : 0 < m+m := by omega
  have he : Even (m+m) := ⟨m,rfl⟩
  obtain ⟨C,_,hb⟩ := smooth_product_input hl hL G H hp he
  refine ⟨_,exp_pos (productTaylorScale (m+m) * C / r),?_⟩
  intro N f h hN hf hd hu hh hh' hs
  exact (hb hf hd hu hh hh').real_moment hN (sqrt_budget hN hs) hr
    (hm.le.trans (by rw [Nat.cast_add]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem smooth_product_radius (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hr : 0 < r) :
    ∃ C > (0:ℝ), ∀ {N : ℕ} {f : Velocity → ℝ} {η : ℝ}, 0 < N →
      GaussianProfile l L f → Differentiable ℝ f → FluxBounds f G H → 0 ≤ η →
      let h := smoothingRadius N η
      let P := tensorDensity (N := N) (smooth h f)
      Integrable (fun V => |tensorDensity f V / P V - 1| ^ r * P V) ∧
      (∫ V, |tensorDensity f V / P V - 1| ^ r * P V) ^ r⁻¹ ≤ C * (√(N:ℝ) * h^2) := by
  obtain ⟨C,hC,hb⟩ := smooth_product_moment hl hL G H hr
  refine ⟨C,hC,?_⟩
  intro N f η hN hf hd hu hη
  obtain ⟨hi,hw⟩ := hb hN hf hd hu (smoothingRadius_pos hN η)
    (smoothingRadius_le_one hN hη) (smoothingRadius_budget hN hη)
  have hg := smooth_profile hl hL hf hd.continuous (smoothingRadius_pos hN η)
    (smoothingRadius_le_one hN hη)
  refine ⟨hi,(Real.rpow_le_rpow (integral_nonneg fun V =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (tensorDensity_pos hg.pos V).le)
      hw (inv_nonneg.mpr hr.le)).trans_eq ?_⟩
  exact Real.rpow_rpow_inv (by positivity) hr.ne'

end FengWangKac.Sharp
