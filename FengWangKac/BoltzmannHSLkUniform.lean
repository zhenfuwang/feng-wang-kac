import FengWangKac.BoltzmannHSLkCubic

/-! # All polynomial moments uniformly in time and in the soft exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


/-- A common increment bound for all admissible angular laws, all exponents
in a compact soft interval and all stopping times. -/
theorem fisher_increment (h₀ : VerySoft γ₀) (n : ℕ) (I M : ℝ) :
    ∃ K > (0 : ℝ), ∀ ⦃b : Angular⦄ ⦃β : ℝ → ℝ⦄
      ⦃ν₀ l D γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      PowerAngles b β ν₀ (π/2) l D → γ ∈ Icc γ₀ (-2) →
      Fisher.SphereGap (unfolded b) Λ → γ ^ 2 ≤ 4 * Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I →
      moment 2 (u 0) ≤ M →
      ∀ t ∈ Icc 0 T, moment (2 * (n + 6)) (u t) ≤ moment (2 * (n + 6)) (u 0) + K := by
  obtain ⟨K,hK,h⟩ := from_cubic h₀ n (sobolevFactor ^ 6 * (I / 4) ^ 3) M
  refine ⟨K,hK,?_⟩
  intro b β ν₀ l D γ Λ T c C a A L u hb hγ hg hd hu hI hM
  have hγ' : VerySoft γ := ⟨h₀.1.trans_le hγ.1, hγ.2⟩
  exact h hb.folded hγ hu hM (fun t ht =>
    (Fisher.regular_cubic hu hb hγ' hg hd ht).trans (cubic_cap hI))

/-- Propagate a high even moment from an initial bound at the very same
order and the initial Fisher information. -/
theorem moments_even (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀)
    (n : ℕ) (I M : ℝ) :
    ∃ K > (0 : ℝ), ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ ^ 2 ≤ 4 * Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I →
      moment (2 * (n + 6)) (u 0) ≤ M →
      ∀ t ∈ Icc 0 T, moment (2 * (n + 6)) (u t) ≤ K := by
  obtain ⟨K,hK,h⟩ := fisher_increment h₀ n I M
  refine ⟨|M| + K, by positivity, ?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu hI hM t ht
  have hE := (moment_le hu.initial (by omega : 0 < 2 * (n + 6)) (by omega : 2 ≤ 2 * (n + 6))).trans hM
  exact (h hb hγ hg hd hu hI hE t ht).trans (add_le_add_right (hM.trans (le_abs_self M)) _)

/-- A uniform upper bound on any polynomial velocity moment. -/
theorem moments (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀)
    (n : ℕ) (I M : ℝ) :
    ∃ K > (0 : ℝ), ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ ^ 2 ≤ 4 * Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I →
      moment (2 * (n + 6)) (u 0) ≤ M →
      ∀ t ∈ Icc 0 T, moment n (u t) ≤ K := by
  obtain ⟨K,hK,h⟩ := moments_even hb h₀ n I M
  refine ⟨K,hK,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu hI hM t ht
  exact (moment_le (hu.slice t ht) (by omega : 0 < 2 * (n + 6)) (by omega)).trans
    (h hγ hg hd hu hI hM t ht)

end Continuation.Uniform
end FengWangKac.Boltzmann
