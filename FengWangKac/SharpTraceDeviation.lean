import FengWangKac.SharpTraceTransport

/-! # A uniform likelihood deviation bound from weak logarithmic derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

theorem trace_deviation (l U G H : ℝ) {r : ℝ} (hr : 1 < r) :
    ∃ C > (0:ℝ), ∀ u, PowerData l U G H u →
      (∀ v, ContinuousOn (fun t => u t v) (Ici 0)) →
      ∀ {n : ℕ} {h : ℝ}, 0 < n → 0 < h → h ≤ 1 → (n:ℝ)*h^2 ≤ 1 →
      ∀ {F P : ℝ → Configuration n → ℝ}, IsWeakKacSolution F → IsWeakKacSolution P →
      (F 0 =ᵐ[volume] tensorDensity (u 0)) →
      (P 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) →
      ∀ t, 0 ≤ t →
      Integrable (fun V => |F t V / P t V - 1| ^ r * P t V) ∧
      (∫ V, |F t V / P t V - 1| ^ r * P t V) ≤ (C * (√(n:ℝ) * h^2)) ^ r := by
  have hr' := zero_lt_one.trans hr
  obtain ⟨m,hm⟩ := exists_nat_gt r
  have hm' : 0 < m := by exact_mod_cast hr'.trans hm
  have hp : 0 < m+m := by omega
  have he : Even (m+m) := ⟨m,rfl⟩
  let D := 1 + ratioConstant l U G H (m+m:ℕ) ^ (m+m)
  refine ⟨_,exp_pos (productTaylorScale (m+m) * D / r),?_⟩
  intro u d hc n h hn hh hh' hs F P hF hP h₀ h₁ t ht
  obtain ⟨hi,hb⟩ := d.deviation hc hn hh hh' hr hF hP h₀ h₁ ht
  have hy := (d.initial_ratio hc hp he hh hh').real_moment hn (sqrt_budget hn hs) hr'
    (hm.le.trans (by rw [Nat.cast_add]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)))
  exact ⟨hi,hb.trans hy.2⟩

end FengWangKac.Sharp
