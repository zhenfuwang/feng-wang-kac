import FengWangKac.OriginalLimitFromInitial
import FengWangKac.SharpInverseParticle

/-! # The inverse-particle rate from the original initial data -/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

theorem inverse_from_initial (a : InitialBounds) :
    ∃ A > (0:ℝ), ∃ C > (0:ℝ), ∀ {f : Velocity → ℝ} (hi : InitialDensity a f),
      ∀ {n : ℕ}, 0 < n →
      (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
        F 0 = tensorDensity f ∧ UniqueWeakKacFrom F) ∧
      ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity f →
        ∀ T, 0 ≤ T → FiniteRate (A * exp (C*T)) T (Landau.flow hi) F := by
  obtain ⟨A,hA,C,hC,h⟩ := inverse_particle_rate a
  refine ⟨A,hA,C,hC,?_⟩
  intro f hi n hn
  obtain ⟨F,hF,h₀,hU,_⟩ := hi.exists_unique_weak_kac hn
  have hu := Landau.reference hi
  have hr := h _ (hu.density hi) hu.solution.nonneg hu.solution.continuous hu.smooth
    (fun t ht => hu.mass t ht.le) hu.fisher hu.solution.equation hn
  rw [hu.initial] at hr
  exact ⟨⟨F,hF,h₀,hU⟩,hr⟩

end FengWangKac.Sharp
