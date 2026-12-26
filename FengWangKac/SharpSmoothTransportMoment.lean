import FengWangKac.SharpSmoothTransportProduct
import FengWangKac.SharpSmoothPowerZ

/-!
# Uniform moment estimate for the difference of the particle laws

This proves the bound on Z = F/P - 1 in the transfer argument, for
every real order greater than one. Both particle laws may be arbitrary
weak Kac solutions with the indicated initial products.
-/

noncomputable section
open Real MeasureTheory

namespace FengWangKac.Sharp

variable {l L r : ℝ}

theorem power_z (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hr : 1 < r) :
    ∃ C > (0:ℝ), ∀ {N : ℕ} {f : Velocity → ℝ} {h : ℝ}, 0 < N →
      GaussianProfile l L f → Differentiable ℝ f → FluxBounds f G H →
      0 < h → h ≤ 1 → (N:ℝ) * h^2 ≤ 1 →
      ∀ {F P : ℝ → Configuration N → ℝ}, IsWeakKacSolution F → IsWeakKacSolution P →
      (F 0 =ᵐ[volume] tensorDensity f) → (P 0 =ᵐ[volume] tensorDensity (smooth h f)) →
      ∀ t, 0 ≤ t →
      Integrable (fun V => |F t V / P t V - 1| ^ r * P t V) ∧
      (∫ V, |F t V / P t V - 1| ^ r * P t V) ≤ (C * (√(N:ℝ) * h^2)) ^ r := by
  obtain ⟨C,hC,hb⟩ := smooth_product_moment hl hL G H (zero_lt_one.trans hr)
  refine ⟨C,hC,?_⟩
  intro N f h hN hf hd hu hh hh' hs F P hF hP h₀ h₁ t ht
  obtain ⟨hi,hw⟩ := smooth_deviation_contraction hN hl hL hf hd hu hh hh' hr hF hP h₀ h₁ ht
  exact ⟨hi,hw.trans (hb hN hf hd hu hh hh' hs).2⟩

theorem power_z_radius (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hr : 1 < r) :
    ∃ C > (0:ℝ), ∀ {N : ℕ} {f : Velocity → ℝ} {η : ℝ}, 0 < N →
      GaussianProfile l L f → Differentiable ℝ f → FluxBounds f G H → 0 ≤ η →
      let h := smoothingRadius N η
      ∀ {F P : ℝ → Configuration N → ℝ}, IsWeakKacSolution F → IsWeakKacSolution P →
      (F 0 =ᵐ[volume] tensorDensity f) → (P 0 =ᵐ[volume] tensorDensity (smooth h f)) →
      ∀ t, 0 ≤ t →
      Integrable (fun V => |F t V / P t V - 1| ^ r * P t V) ∧
      (∫ V, |F t V / P t V - 1| ^ r * P t V) ^ r⁻¹ ≤ C * (√(N:ℝ) * h^2) := by
  obtain ⟨C,hC,hb⟩ := power_z hl hL G H hr
  refine ⟨C,hC,?_⟩
  intro N f η hN hf hd hu hη h F P hF hP h₀ h₁ t ht
  obtain ⟨hi,hw⟩ := hb hN hf hd hu (smoothingRadius_pos hN η)
    (smoothingRadius_le_one hN hη) (smoothingRadius_budget hN hη) hF hP h₀ h₁ t ht
  have hn : 0 ≤ ∫ V, |F t V / P t V - 1| ^ r * P t V := by
    apply integral_nonneg_of_ae
    filter_upwards [hP.nonneg t ht] with V hv
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hv
  have hr' := zero_lt_one.trans hr
  refine ⟨hi,(Real.rpow_le_rpow hn hw (inv_nonneg.mpr hr'.le)).trans_eq ?_⟩
  exact Real.rpow_rpow_inv (by positivity) hr'.ne'

end FengWangKac.Sharp
