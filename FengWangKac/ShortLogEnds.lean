import FengWangKac.ShortLogEndsBasic
import FengWangKac.ShortLogMarginal

/-! # Logarithmic endpoint estimates for the high-energy particle branch -/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortLog

/-- The error at each end of the short-time comparison depends only on the
initial Gaussian constant. The two endpoint laws may have different marginals. -/
theorem particle_ends {L : ℝ} (hL : 0 < L) :
    ∃ B > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ {N : ℕ}, 0 < N → ∀ {F : ℝ → Configuration N → ℝ}, IsWeakKacSolution F →
      F 0 = tensorDensity (u 0) → ∀ s, 0 < s → 3*s ≤ 1/(64*π*L) →
      (∫ V, logTensor (u 0) V * ShortTail.branch L (F 0) V) ≤
        (∫ V, ShortPair.test (u s) s V * ShortTail.branch L (F 0) V) +
          B*N*exp (-2*(N:ℝ)) ∧
      (∫ V, ShortPair.test (u (2*s)) s V * ShortTail.branch L (F (3*s)) V) ≤
        (∫ V, logTensor (u (3*s)) V * ShortTail.branch L (F (3*s)) V) +
          B*N*exp (-2*(N:ℝ)) := by
  obtain ⟨A,hA,α,hα,hg⟩ := samples hL
  obtain ⟨B,hB,hb⟩ := marginal_ends hL hα hA
  refine ⟨B,hB,?_⟩
  intro a he u h n hn F hF hi s hs ht
  have hs₂ : 0 < 2*s := by positivity
  have hs₃ : 0 < 3*s := by positivity
  have hd := branch_data he h hn hF hi 0 le_rfl
  have hd' := branch_data he h hn hF hi (3*s) hs₃.le
  obtain ⟨g,hg₀⟩ := hg hd.1 hd.2.1 hd.2.2
  obtain ⟨j,hg₁⟩ := hg hd'.1 hd'.2.1 hd'.2.2
  rw [hg₀.log hα h (le_refl 0),hg₀.test hα h hs hs,
      hg₁.test hα h hs₂ hs,hg₁.log hα h hs₃.le]
  exact ⟨(hb he u h s hs ht g hg₀.admissible).1,(hb he u h s hs ht j hg₁.admissible).2⟩

end FengWangKac.ShortLog
