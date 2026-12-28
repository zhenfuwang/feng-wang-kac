import FengWangKac.BoltzmannAppendixProjectedSites

/-! # Decay and diagonal cancellations for the original and shifted products -/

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

def baseline (f : Velocity → ℝ) : RayField := rayProduct f observation incoming

def scattering (f : Velocity → ℝ) (θ : ℝ) : RayField :=
  rayProduct f (fired θ) (returned θ) - baseline f

def displaced (f : Velocity → ℝ) (θ : ℝ) : RayField :=
  rayProduct f (shifted θ) incoming - baseline f

theorem field_sub (hΦ : Differentiable ℝ Φ) (hΨ : Differentiable ℝ Ψ) :
    fderiv ℝ (Φ-Ψ) = fderiv ℝ Φ - fderiv ℝ Ψ :=
  funext fun y => fderiv_sub (hΦ y) (hΨ y)

theorem field_sub_second (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 2 Ψ) :
    fderiv ℝ (fderiv ℝ (Φ-Ψ)) = fderiv ℝ (fderiv ℝ Φ) - fderiv ℝ (fderiv ℝ Ψ) := by
  rw [field_sub (hΦ.differentiable (by norm_num)) (hΨ.differentiable (by norm_num))]
  exact funext fun y => fderiv_sub ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl y)
    ((hΨ.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl y)

theorem RayDecay.sub (h : RayDecay Φ L) (h' : RayDecay Ψ M) : RayDecay (Φ-Ψ) (L+M) := by
  refine ⟨h.smooth.sub h'.smooth,add_nonneg h.nonneg h'.nonneg,fun v x => ?_,
    fun v x => ?_,fun v x => ?_⟩
  · rw [Pi.sub_apply,add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.value v x) (h'.value v x))
  · rw [field_sub h.diff h'.diff,Pi.sub_apply,add_mul]
    exact (norm_sub_le (fderiv ℝ Φ _) (fderiv ℝ Ψ _)).trans
      (add_le_add (h.first v x) (h'.first v x))
  rw [field_sub_second h.smooth h'.smooth,Pi.sub_apply,add_mul]
  exact (norm_sub_le (fderiv ℝ (fderiv ℝ Φ) _) (fderiv ℝ (fderiv ℝ Ψ) _)).trans
    (add_le_add (h.second v x) (h'.second v x))

theorem scattering_decay (hf : ContDiff ℝ 2 f) (hj : Jet 8 2 f L) (hθ : FoldAngle θ) :
    RayDecay (scattering f θ) (128*L^2) := by
  rw [show 128*L^2 = 64*L^2 + 64*L^2 by ring]
  exact ((impact_projection hθ).bound hf hj).sub (initial_projection.bound hf hj)

theorem displaced_decay (hf : ContDiff ℝ 2 f) (hj : Jet 8 2 f L) (hθ : FoldAngle θ) :
    RayDecay (displaced f θ) (128*L^2) := by
  rw [show 128*L^2 = 64*L^2 + 64*L^2 by ring]
  exact ((shifted_projection hθ).bound hf hj).sub (initial_projection.bound hf hj)

theorem scattering_zero (f : Velocity → ℝ) (θ : ℝ) : Vanishes (scattering f θ) := by
  intro v
  simp [scattering,baseline,rayProduct,fired,returned,impulse,observation_eq,
    longitudinal_eq,lateral_eq,incoming_eq,diagonal]

theorem displaced_zero (f : Velocity → ℝ) (θ : ℝ) : Vanishes (displaced f θ) := by
  intro v
  simp [displaced,baseline,rayProduct,shifted,observation_eq,lateral_eq,diagonal]

theorem scattering_flat (hf : ContDiff ℝ 2 f) (θ : ℝ) : Flat (scattering f θ) := by
  intro v
  have hd := hf.differentiable (by norm_num)
  have hc (P Q : Projection) := (rayProduct_smooth hf P Q).differentiable (by norm_num)
  rw [scattering,baseline,field_sub (hc _ _) (hc _ _),Pi.sub_apply,sub_eq_zero]
  refine ContinuousLinearMap.ext fun d => ?_
  rw [rayProduct_first hd,rayProduct_first hd]
  have he : impulse θ (diagonal v) = 0 := by
    simp [impulse,longitudinal_eq,lateral_eq,diagonal]
  unfold diagonal at he
  simp only [fired,returned,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,he,
    add_zero,sub_zero,observation_eq,incoming_eq,diagonal,map_add,map_sub]
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
