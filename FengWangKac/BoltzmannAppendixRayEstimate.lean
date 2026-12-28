import FengWangKac.BoltzmannAppendixRayProduct

/-! # An angle-independent polynomial majorant for sampled products -/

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
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

theorem project_norm (h : ‖P₁‖ ≤ 4) (hd : ‖d₁‖ = 1) : ‖P₁ d₁‖ ≤ 4 := by
  simpa only [hd,mul_one] using P₁.le_of_opNorm_le h d₁

theorem project_one (hf : Jet 8 2 f L) (h : ‖P₁‖ ≤ 4) (y : RayPoint) (hd : ‖d₁‖ = 1) :
    |fderiv ℝ f (P₁ y) (P₁ d₁)| ≤ L * tail 8 (P₁ y) * 4 :=
  (eval_bound _ _).trans (mul_le_mul (hf.derivative.value _) (project_norm h hd)
    (norm_nonneg _) ((norm_nonneg _).trans (hf.derivative.value _)))

theorem project_two (hf : Jet 8 2 f L) (h : ‖P₁‖ ≤ 4) (y : RayPoint)
    (hd : ‖d₁‖ = 1) (he : ‖d₂‖ = 1) :
    |fderiv ℝ (fderiv ℝ f) (P₁ y) (P₁ d₁) (P₁ d₂)| ≤ L * tail 8 (P₁ y) * 4 * 4 := by
  have hp := tail_pos 8 (P₁ y)
  have hl := hf.nonneg
  exact (bilinear_bound _ _ _).trans (mul_le_mul
    (mul_le_mul (hf.derivative.derivative.value _) (project_norm h hd) (norm_nonneg _)
      (by positivity)) (project_norm h he) (norm_nonneg _) (by positivity))

theorem abs_mul_price {p q a b : ℝ} (hp : |p| ≤ a) (hq : |q| ≤ b) : |p*q| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)

theorem Projected.bound (h : Projected P₁ P₂) (hf : ContDiff ℝ 2 f) (hj : Jet 8 2 f L) :
    RayDecay (rayProduct f P₁ P₂) (64*L^2) := by
  have hv (w) : |f w| ≤ L * tail 8 w := (Real.norm_eq_abs _).symm.le.trans (hj.value w)
  have ht (v x) := mul_le_mul_of_nonneg_left (h.tails v x) (sq_nonneg L)
  have hp (v x) := mul_nonneg (sq_nonneg L) (tail_pos 4 (partner v x)).le
  refine ⟨rayProduct_smooth hf _ _,by positivity,fun v x => ?_,fun v x => ?_,fun v x => ?_⟩
  · rw [rayProduct]
    linarith only [abs_mul_price (hv (P₁ (node v x))) (hv (P₂ (node v x))),ht v x,hp v x]
  · have hx := hp v x
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun d hd => ?_
    rw [Real.norm_eq_abs,rayProduct_first hj.smooth]
    refine (abs_add_le _ _).trans ?_
    have h₁ := abs_mul_price (project_one hj h.left (node v x) hd) (hv (P₂ (node v x)))
    have h₂ := abs_mul_price (hv (P₁ (node v x))) (project_one hj h.right (node v x) hd)
    linarith only [h₁,h₂,ht v x,hx]
  have hx := hp v x
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun d hd =>
    ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun e he => ?_
  rw [Real.norm_eq_abs,rayProduct_second hf]
  have h₁ := abs_mul_price (project_two hj h.left (node v x) hd he) (hv (P₂ (node v x)))
  have h₂ := abs_mul_price (project_one hj h.left (node v x) he) (project_one hj h.right (node v x) hd)
  have h₃ := abs_mul_price (project_one hj h.left (node v x) hd) (project_one hj h.right (node v x) he)
  have h₄ := abs_mul_price (hv (P₁ (node v x))) (project_two hj h.right (node v x) hd he)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    ((abs_add_le _ _).trans (add_le_add h₃ h₄))).trans ?_)
  linarith only [ht v x]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
