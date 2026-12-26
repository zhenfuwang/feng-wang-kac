import FengWangKac.FiniteTime

/-!
# Integral comparison for the shifted first-marginal entropy

Treat the power dissipation as integrable forcing. Its time integral is
bounded uniformly in the particle count. The comparison only needs an
upper increment inequality for the shifted entropy.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp.First

theorem comparison {N : ℕ} {T C M : ℝ} {E g D : ℝ → ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hi : IntervalIntegrable g volume 0 T) (hd : IntervalIntegrable D volume 0 T)
    (hn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] D)
    (hbound : (∫ s in (0:ℝ)..T, D s) ≤ M)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (he : ∀ t ∈ Icc 0 T, E t ≤ ∫ s in (0:ℝ)..t, g s)
    (hg : ∀ᵐ s ∂volume.restrict (Ioc 0 T), g s ≤ C * E s + C / (N:ℝ)^2 * (1 + D s)) :
    ∀ t ∈ Icc 0 T, E t ≤ C * (T + M) * exp (C * T) / (N:ℝ)^2 := by
  let b (s : ℝ) := C / (N:ℝ)^2 * (1 + D s)
  let δ := C / (N:ℝ)^2 * (T + M)
  have hb : IntervalIntegrable b volume 0 T :=
    ((intervalIntegrable_const (c := (1:ℝ))).add hd).const_mul _
  have h₀ : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] b := by
    filter_upwards [hn] with s hs
    exact mul_nonneg (by positivity) (add_nonneg zero_le_one hs)
  have hδ : (∫ s in (0:ℝ)..T, b s) ≤ δ := by
    unfold b δ
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hd,intervalIntegral.integral_const,
      smul_eq_mul,sub_zero,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hbound) (by positivity)
  have hsub (t) (ht : t ∈ Icc 0 T) : uIcc (0:ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  intro t ht
  calc
    E t ≤ δ * exp (C * t) := by
      refine integral_gronwall ht.1 hC ((hi.sub hb).mono_set (hsub t ht))
        (fun s hs => hE s ⟨hs.1,hs.2.trans ht.2⟩) ?_ ?_
      · intro s hs
        have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
        have hle := intervalIntegral.integral_mono_interval le_rfl hs.1 hs'.2 h₀ hb
        rw [intervalIntegral.integral_sub (hi.mono_set (hsub s hs')) (hb.mono_set (hsub s hs'))]
        linarith only [he s hs',hle,hδ]
      · apply ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
        filter_upwards [hg] with s hs
        exact sub_le_iff_le_add.mpr hs
    _ ≤ δ * exp (C * T) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC)) (by unfold δ; positivity)
    _ = _ := by unfold δ; ring

end FengWangKac.Sharp.First
