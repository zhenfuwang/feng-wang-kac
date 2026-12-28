import FengWangKac.SharpInverseFromInitial
import FengWangKac.SharpLocalUpper

/-! # Optimal local upper bounds and global entropy bounds for the same solution -/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

/-- The full and local estimates hold for the same pair of Cauchy problems.
Only the local constant needs the time horizon in advance. -/
theorem rates_from_initial (a : InitialBounds) :
    ∃ A > (0:ℝ), ∃ C > (0:ℝ), ∀ T, 0 ≤ T → ∃ K > (0:ℝ),
      ∀ {f : Velocity → ℝ} (hi : InitialDensity a f),
      ∀ {n : ℕ}, 0 < n →
      (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
        F 0 = tensorDensity f ∧ UniqueWeakKacFrom F) ∧
      ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity f →
        FiniteRate (A * exp (C*T)) T (Landau.flow hi) F ∧ LocalRates K T F (Landau.flow hi) := by
  obtain ⟨A,hA,C,hC,h⟩ := inverse_from_initial a
  refine ⟨A,hA,C,hC,fun T hT => ?_⟩
  obtain ⟨K,hK,hk⟩ := sharp_local_rate a hT
  refine ⟨K,hK,?_⟩
  intro f hi n hn
  have hu := Landau.reference hi
  have hr := hk _ (hu.density hi) hu.solution.nonneg hu.solution.continuous hu.smooth
    (fun t ht => hu.mass t ht.le) hu.fisher hu.solution.equation hn
  rw [hu.initial] at hr
  exact ⟨(h hi hn).1,fun F hF h₀ => ⟨(h hi hn).2 F hF h₀ T hT,hr F hF h₀⟩⟩

end FengWangKac.Sharp
