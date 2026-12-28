import FengWangKac.BoltzmannAppendixSlopePrinciple

/-! # Restoring diagonal flatness by pairing opposite half-angle shifts -/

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

theorem field_add (hΦ : Differentiable ℝ Φ) (hΨ : Differentiable ℝ Ψ) :
    fderiv ℝ (Φ+Ψ) = fderiv ℝ Φ + fderiv ℝ Ψ :=
  funext fun y => fderiv_add (hΦ y) (hΨ y)

theorem field_add_second (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 2 Ψ) :
    fderiv ℝ (fderiv ℝ (Φ+Ψ)) = fderiv ℝ (fderiv ℝ Φ) + fderiv ℝ (fderiv ℝ Ψ) := by
  rw [field_add (hΦ.differentiable (by norm_num)) (hΨ.differentiable (by norm_num))]
  exact funext fun y => fderiv_add ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl y)
    ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl y)

theorem RayDecay.add (h : RayDecay Φ L) (h' : RayDecay Ψ M) : RayDecay (Φ+Ψ) (L+M) := by
  refine ⟨h.smooth.add h'.smooth,add_nonneg h.nonneg h'.nonneg,fun v x => ?_,
    fun v x => ?_,fun v x => ?_⟩
  · rw [Pi.add_apply,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.value v x) (h'.value v x))
  · rw [field_add h.diff h'.diff,Pi.add_apply,add_mul]
    exact (norm_add_le (fderiv ℝ Φ _) (fderiv ℝ Ψ _)).trans
      (add_le_add (h.first v x) (h'.first v x))
  rw [field_add_second h.smooth h'.smooth,Pi.add_apply,add_mul]
  exact (norm_add_le (fderiv ℝ (fderiv ℝ Φ) _) (fderiv ℝ (fderiv ℝ Ψ) _)).trans
    (add_le_add (h.second v x) (h'.second v x))

theorem opposite_projection (hθ : FoldAngle θ) : Projected (shifted (-θ)) incoming := by
  refine ⟨?_,incoming_op.trans (by norm_num),fun v x => ?_⟩
  · rw [shifted]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,neg_div,tan_neg,abs_neg]
    linarith only [observation_op,(mul_le_of_le_one_right (abs_nonneg _) lateral_op).trans hθ.half_tan,
      sin_le_one θ]
  rw [incoming_at]
  exact (mul_le_of_le_one_left (tail_pos _ _).le (tail_one _ _)).trans (tail_anti (by decide) _)

theorem opposite_decay (hf : ContDiff ℝ 2 f) (hj : Jet 8 2 f L) (hθ : FoldAngle θ) :
    RayDecay (displaced f (-θ)) (128*L^2) := by
  rw [show 128*L^2 = 64*L^2 + 64*L^2 by ring]
  exact ((opposite_projection hθ).bound hf hj).sub (initial_projection.bound hf hj)

def balanced (f : Velocity → ℝ) (θ : ℝ) := displaced f θ + displaced f (-θ)

theorem balanced_decay (hf : ContDiff ℝ 2 f) (hj : Jet 8 2 f L) (hθ : FoldAngle θ) :
    RayDecay (balanced f θ) (256*L^2) := by
  rw [show 256*L^2 = 128*L^2 + 128*L^2 by ring]
  exact (displaced_decay hf hj hθ).add (opposite_decay hf hj hθ)

theorem displaced_smooth (hf : ContDiff ℝ 2 f) (θ : ℝ) : ContDiff ℝ 2 (displaced f θ) :=
  (rayProduct_smooth hf _ _).sub (rayProduct_smooth hf _ _)

theorem balanced_zero (f : Velocity → ℝ) (θ : ℝ) : Vanishes (balanced f θ) := by
  intro v
  rw [balanced,Pi.add_apply,displaced_zero f θ v,displaced_zero f (-θ) v,add_zero]

theorem balanced_flat (hf : ContDiff ℝ 2 f) (θ : ℝ) : Flat (balanced f θ) := by
  intro v
  have hd := hf.differentiable (by norm_num)
  have hc (P Q : Projection) := (rayProduct_smooth hf P Q).differentiable (by norm_num)
  have hi (t) := (displaced_smooth hf t).differentiable (by norm_num)
  rw [balanced,field_add (hi θ) (hi (-θ)),Pi.add_apply]
  refine ContinuousLinearMap.ext fun d => ?_
  simp only [displaced,baseline,field_sub (hc _ _) (hc _ _),Pi.sub_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,
    rayProduct_first hd,shifted,ContinuousLinearMap.smul_apply,neg_div,tan_neg,
    observation_eq,incoming_eq,lateral_eq,diagonal,smul_zero,add_zero,
    map_add,map_smul,smul_eq_mul]
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
