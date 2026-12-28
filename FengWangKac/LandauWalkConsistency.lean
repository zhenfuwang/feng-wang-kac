import FengWangKac.LandauWalkRate

/-! # Uniform error of the discrete nonlinear generator -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}

theorem consistency (𝓜 : Model R) (hB : 0 < B) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (f : Velocity → ℝ), 0 < δ → Data R B f → Bounds 3 f K →
      ∀ x, |rate 𝓜 δ f x - generator 𝓜 f x| ≤ C * √δ := by
  obtain ⟨L,hL,hl⟩ := 𝓜.bound
  refine ⟨thirdCost K L * √B * B,by unfold thirdCost secondCost; positivity,?_⟩
  intro δ f hd hf hk x
  rw [rate_eq 𝓜 hd hf.smooth,generator,add_sub_add_right_eq_sub,diffusion]
  apply mix_diff
  intro i
  refine mean_diff 𝓜.law (quotient_int _ (𝓜.regular i) hf.smooth _ _)
    (𝓜.law.integrable (test_cont (𝓜.regular i) hf.smooth _)) ?_
  intro w hw
  refine (sample_error hf hk (hl i w hw x) hd).trans_eq ?_
  rw [Real.sqrt_mul hd.le]
  ring

theorem mesh_error (𝓜 : Model R) (h : Start R B T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Mesh 𝓜 B T f) (j : ℕ), j ≤ p.length → ∀ x,
      |rate 𝓜 p.dt (p.u j) x - generator 𝓜 (p.u j) x| ≤ C * √p.dt := by
  obtain ⟨K,hK,hk⟩ := uniform_bounds 𝓜 h 3
  obtain ⟨C,hC,hc⟩ := consistency 𝓜 (add_pos h.level (growth_pos h.level)) hK
  exact ⟨C,hC,fun p j hj => hc _ _ p.positive (p.capped hj) (hk p j hj)⟩

end Walk

end Landau

end FengWangKac
