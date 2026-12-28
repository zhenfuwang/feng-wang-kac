import FengWangKac.BoltzmannAppendixJetCone

/-! # Quadratic velocity decay of the very soft convolution with a fourth-order tail -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}

def convolutionCost (γ : ℝ) := 8 * momentCost γ 1 (∫ v, tail 4 v)

theorem convolutionCost_nonneg (γ : ℝ) : 0 ≤ convolutionCost γ :=
  mul_nonneg (by norm_num) (momentCost_nonneg _ zero_le_one
    (integral_nonneg (fun v => (tail_pos 4 v).le)))

theorem convolution_split (v : Velocity) (x : Spin) :
    bracket v ^ 2 * tail 4 (partner v x) ≤
      4 * (spinWeight x * tail 4 (partner v x) + spinWeight x * tail 4 (partner 0 x)) := by
  have hp := bracket_pos (partner v x)
  have hq := bracket_pos (partner 0 x)
  have he : bracket (partner 0 x) ^ 2 = spinWeight x := by
    rw [bracket_sq,partner,zero_sub,norm_neg,spoke_norm,sq_abs,spinWeight]
  have hx : bracket v ≤ bracket (partner 0 x) + bracket (partner v x) := by
    refine (bracket_le_dist_add v (partner v x)).trans (add_le_add_right ?_ _)
    simpa [partner] using norm_le_bracket (partner 0 x)
  rw [← he]
  rcases le_total (bracket (partner v x)) (bracket (partner 0 x)) with hl|hl
  · have hb : bracket v ≤ 2*bracket (partner 0 x) := by linarith only [hx,hl]
    have hk := pow_le_pow_left₀ (bracket_pos v).le hb 2
    have hi := mul_le_mul_of_nonneg_right hk (tail_pos 4 (partner v x)).le
    linarith only [hi,mul_nonneg (sq_nonneg (bracket (partner 0 x))) (tail_pos 4 (partner 0 x)).le]
  have hb : bracket v ≤ 2*bracket (partner v x) := by linarith only [hx,hl]
  have hk := pow_le_pow_left₀ (bracket_pos v).le hb 2
  have hi := mul_le_mul_of_nonneg_right hk (tail_pos 4 (partner v x)).le
  have hh : bracket (partner v x)^2 * tail 4 (partner v x) ≤
      bracket (partner 0 x)^2 * tail 4 (partner 0 x) := by
    unfold tail
    field_simp
    exact pow_le_pow_left₀ hq.le hl _
  linarith only [hi,hh,mul_nonneg (sq_nonneg (bracket (partner 0 x))) (tail_pos 4 (partner v x)).le]

theorem convolution (hγ : VerySoft γ) (v : Velocity) :
    Expected (spinLaw γ) (fun x => bracket v ^ 2 * tail 4 (partner v x))
      (convolutionCost γ) := by
  have h : Input (tail 4) 1 :=
    ⟨tail_continuous _,fun _ => (tail_pos _ _).le,tail_one _,tail_int le_rfl⟩
  have he := ((h.moment hγ v).add (h.moment hγ 0)).scale (show (0:ℝ) ≤ 4 by norm_num)
  refine (he.mono ?_ (fun x => mul_nonneg (sq_nonneg _) (tail_pos _ _).le)
    (convolution_split v)).trans ?_
  · exact (continuous_const.mul ((tail_continuous 4).comp
      (continuous_partner continuous_const continuous_id))).measurable
  unfold convolutionCost
  exact le_of_eq (by ring)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
