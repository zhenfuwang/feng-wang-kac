import FengWangKac.BoltzmannHSEoDrift

/-! # Uniform peak inequalities along the vanishing angular perturbation scheme -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Viscosity

theorem scheme_drift (H : Balance γ ν₀ σ k)
    (hp : σ*k < p) (hq : p < q) (hu : q < ν₀*k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (S : Scheme b γ f) :
    ∃ G > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ n : ℕ, ∀ t ≥ 0,
      Drift (S.law n) (exponent γ n) p q G M (S.path n t) := by
  obtain ⟨G,hG,M,hM,h⟩ := drift H hp hq hu hb (add_pos b.second_pos S.extra.second_pos) f
  refine ⟨G,hG,M,hM,fun n t ht => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.regular n t ht
  exact h (Dominates.of_scheme S n) (S.kinetic n) (exponent_range S.below n).1.le
    (S.gap n) (Scheme.square γ n) hs (S.initial n) t (right_mem_Icc.mpr ht)

theorem stopped_drift (H : Balance γ ν₀ σ k)
    (hp : σ*k < p) (hq : p < q) (hu : q < ν₀*k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (f : Velocity → ℝ) :
    ∃ G > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ ⦃Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → u 0 = f →
      ∀ t ∈ Icc 0 T, Drift b γ p q G M (u t) := by
  obtain ⟨G,hG,M,hM,h⟩ := drift H hp hq hu hb b.second_pos f
  exact ⟨G,hG,M,hM,fun _ _ _ _ _ _ _ _ hg hd hs hi =>
    h (Dominates.refl hb) H.soft le_rfl hg hd hs hi⟩


end FengWangKac.Boltzmann.Continuation.Partial
