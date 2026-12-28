import FengWangKac.LandauWalkStep

/-! # Stepwise linear growth under bounds through the preceding order -/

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

theorem step_growth (𝓜 : Model R) (n : ℕ) (hB : 0 < B) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Velocity → ℝ) (δ M : ℝ), Data R B f → 0 ≤ δ → δ*B ≤ 1 →
      (∀ y, ‖bundle n f y‖ ≤ K) → (∀ y, ‖bundle (n+1) f y‖ ≤ M) →
      ∀ x, ‖bundle (n+1) (step 𝓜 δ f) x‖ ≤ (1+C*δ)*M := by
  obtain ⟨A,hA,ha⟩ := sweep_bound 𝓜 (n+1) hB
  obtain ⟨C,hC,hc⟩ := reaction_bound 𝓜.smooth 𝓜.support (n+1) hK
  refine ⟨A+C,by positivity,?_⟩
  intro f δ M hf hd hs hk hm x
  have hb (I : Word) (hi : I.length < n+1) (y : Velocity) : |partialD I f y| ≤ K :=
    (component (Nat.le_of_lt_succ hi) _ _).trans (hk y)
  have hr := hc f M hf.smooth hm (hb [] (by simp)) hb x
  rw [step_bundle 𝓜 hf.smooth]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
  exact (add_le_add (ha f δ M hf hd hs hm x)
    (mul_le_mul_of_nonneg_left hr hd)).trans_eq (by ring)

end Walk

end Landau

end FengWangKac
