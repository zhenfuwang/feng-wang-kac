import FengWangKac.BoltzmannAppendixJets

/-! # Localization of both normalized derivatives at fixed regularization -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem exterior_algebra (hs : 0 < s) (hm : 0 ≤ M) (he : 0 < ε)
    (hv : (4*s*M + 2*M^2 + M + 2*s)/(ε*s) ≤ ‖v‖) :
    2*s + (M+M^2) + (2*s*‖v‖ + M)^2 ≤ (4*s+ε) * (s*bracket v^2) := by
  have hn := norm_le_bracket v
  have hb := bracket_ge_one v
  have ht := (div_le_iff₀ (by positivity : 0 < ε*s)).mp (hv.trans hn)
  have hx := mul_le_mul_of_nonneg_right ht (bracket_pos v).le
  have hy := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*M^2 + M + 2*s)
  have hz := pow_le_pow_left₀ (by positivity : 0 ≤ 2*s*‖v‖+M)
    (add_le_add_right (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*s)) M) 2
  linarith only [hx,hy,hz]

/-- The localization radius may depend on the cutoff. The threshold does not. -/
theorem Orbit.exterior (h : Orbit b γ u T s)
    (hb : ∀ t ∈ Icc (0:ℝ) T, TwoGaussians (u t) c C s A) (he : 0 < ε) :
    ∃ R, ∀ t ∈ Icc (0:ℝ) T, ∀ v, R ≤ ‖v‖ →
      ‖slope (u t) v‖^2 ≤ (4*s+ε)*height C s (u t) v ∧
      ‖bend (u t) v‖ ≤ (4*s+ε)*height C s (u t) v := by
  obtain ⟨M,hm,hcap⟩ := h.relative
  have hs := h.parameter
  refine ⟨(4*s*M + 2*M^2 + M + 2*s)/(ε*s),fun t ht v hv => ?_⟩
  have hw : Weight (u t) c C s A := ⟨hb t ht,h.smooth ht⟩
  obtain ⟨h₁,h₂⟩ := physical_log_bounds hw.smooth hw.pos hs (hcap t ht)
  have hx := (exterior_algebra hs hm he hv).trans
    (mul_le_mul_of_nonneg_left (hw.coercive v) (by positivity))
  have hy : ‖slope (u t) v‖ ^ 2 ≤ (2*s*‖v‖+M)^2 := by
    rw [hw.score]
    exact pow_le_pow_left₀ (norm_nonneg _) (h₁ v) _
  exact ⟨hy.trans ((le_add_of_nonneg_left (by positivity)).trans hx),
    (hw.bend_bound v).trans ((add_le_add (h₂ v) hy).trans hx)⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
