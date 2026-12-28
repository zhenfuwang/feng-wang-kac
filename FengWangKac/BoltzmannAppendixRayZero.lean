import FengWangKac.BoltzmannAppendixRayDecay

/-! # Propagation of diagonal vanishing orders to the full spin domain -/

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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

theorem reserve_power (hm : 0 ≤ M) (hx : 0 < z₀.1) (k : ℕ)
    (ha : a ≤ M * reserve v z₀) (hb : a ≤ M * z₀.1^k) :
    a ≤ M * reserve v z₀ * z₀.1^k := by
  rcases le_total z₀.1 1 with hh|hh
  · exact hb.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hm (reserve_small _ ⟨hx,hh⟩)) (pow_nonneg hx.le _))
  exact ha.trans (le_mul_of_one_le_right (mul_nonneg hm (reserve_pos _ _).le) (one_le_pow₀ hh))

theorem RayDecay.linear (h : RayDecay Φ M) (hz : Vanishes Φ) (v : Velocity) (hx : 0 < z₀.1) :
    |Φ (node v z₀)| ≤ M * reserve v z₀ * z₀.1 := by
  have he := node_increment (v := v) h.diff hx fun r _ =>
    (h.first _ _).trans (mul_le_of_le_one_right h.nonneg (tail_one _ _))
  rw [hz v,sub_zero,Real.norm_eq_abs] at he
  simpa only [pow_one] using reserve_power h.nonneg hx 1 (h.reserve_value v z₀)
    (by rw [pow_one];exact he)

theorem RayDecay.linear_first (h : RayDecay Φ M) (hz : Flat Φ) (v : Velocity)
    (x : Spin) (hx : 0 ≤ x.1) :
    ‖fderiv ℝ Φ (node v x)‖ ≤ M*x.1 := by
  rcases hx.eq_or_lt with he|he
  · obtain ⟨r,F⟩ := x
    change 0 = r at he
    subst r
    rw [node_zero,hz v,norm_zero]
    simp
  have he' := node_increment (v := v) h.diff' he fun r _ =>
    (h.second _ _).trans (mul_le_of_le_one_right h.nonneg (tail_one _ _))
  rwa [hz v,sub_zero] at he'

theorem RayDecay.vanishing_derivative (h : RayDecay Φ M) (hz : Flat Φ)
    (v : Velocity) (hx : 0 < z₀.1) :
    ‖fderiv ℝ Φ (node v z₀)‖ ≤ M * reserve v z₀ * z₀.1 := by
  simpa only [pow_one] using reserve_power h.nonneg hx 1 (h.reserve_first v z₀)
    (by rw [pow_one];exact h.linear_first hz v _ hx.le)

theorem RayDecay.quadratic (h : RayDecay Φ M) (hz : Vanishes Φ) (hf : Flat Φ)
    (v : Velocity) (hx : 0 < z₀.1) :
    |Φ (node v z₀)| ≤ M * reserve v z₀ * z₀.1^2 := by
  refine reserve_power h.nonneg hx 2 (h.reserve_value _ _) ?_
  have he := node_increment (v := v) h.diff hx fun r hr =>
    (h.linear_first hf v (r,z₀.2) hr.1).trans (mul_le_mul_of_nonneg_left hr.2.le h.nonneg)
  rw [hz v,sub_zero,Real.norm_eq_abs,mul_assoc,← sq] at he
  exact he

theorem RayDecay.damped (h : RayDecay Φ M) (hz : Vanishes Φ) (v : Velocity) : Damped Φ v :=
  damped_of_reserve h.nonneg (fun _ _ => h.reserve_value _ _) (fun _ hx => h.linear hz _ hx)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
