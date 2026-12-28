import FengWangKac.LandauWalkConsistency

/-! # Uniform bounds for the discrete and continuous generators -/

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

theorem reaction_abs (𝓜 : Model R) (hf : Data R B f) (x : Velocity) :
    |reaction 𝓜.source f x| ≤ growth B := by
  have hs := 𝓜.range x
  rw [reaction,abs_mul,abs_mul,abs_of_nonneg hs.1]
  exact mul_le_mul hs.2 (by rw [sq]; exact mul_self_le_mul_self (abs_nonneg _) (hf.bound x))
    (mul_self_nonneg _) (by positivity)

theorem generator_bound (𝓜 : Model R) (hB : 0 < B) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, Data R B f → Bounds 2 f K →
      ∀ x, |generator 𝓜 f x| ≤ C := by
  obtain ⟨L,hL,hl⟩ := 𝓜.bound
  refine ⟨B*secondCost K L/2 + growth B,
    add_pos (by unfold secondCost; positivity) (growth_pos hB),?_⟩
  intro f hf hk x
  refine (abs_add_le _ _).trans (add_le_add ?_ (reaction_abs 𝓜 hf x))
  apply mix_abs
  intro i
  apply mean_abs
  intro w hw
  rw [test,abs_div,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  exact div_le_div_of_nonneg_right (mul_le_mul (hf.bound w)
    (second_bound hf.smooth hk (hl i w hw x) x) (abs_nonneg _) hB.le) (by norm_num)

theorem rate_bound (𝓜 : Model R) (h : Start R B T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Mesh 𝓜 B T f) (j : ℕ), j ≤ p.length →
      ∀ x, |rate 𝓜 p.dt (p.u j) x| ≤ C := by
  obtain ⟨K,hK,hk⟩ := uniform_bounds 𝓜 h 2
  obtain ⟨A,hA,ha⟩ := generator_bound 𝓜 (add_pos h.level (growth_pos h.level)) hK
  obtain ⟨C,hC,hc⟩ := mesh_error 𝓜 h
  refine ⟨C+A,by positivity,?_⟩
  intro p j hj x
  have he : √p.dt ≤ 1 := by simpa using Real.sqrt_le_sqrt p.small
  have hd := (hc p j hj x).trans (mul_le_of_le_one_right hC.le he)
  have ht := (abs_sub_abs_le_abs_sub _ _).trans hd
  linarith only [ht,ha _ (p.capped hj) (hk p j hj) x]

end Walk

end Landau

end FengWangKac
