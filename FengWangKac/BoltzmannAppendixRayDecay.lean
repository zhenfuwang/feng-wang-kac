import FengWangKac.BoltzmannAppendixReserve

/-! # Decay of a ray field and its first two Cartesian derivatives -/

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

/-- The partner tail is uniform in the observation point and the frame. -/
structure RayDecay (Φ : RayField) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 Φ
  nonneg : 0 ≤ M
  value : ∀ v x, |Φ (node v x)| ≤ M * tail 4 (partner v x)
  first : ∀ v x, ‖fderiv ℝ Φ (node v x)‖ ≤ M * tail 4 (partner v x)
  second : ∀ v x, ‖fderiv ℝ (fderiv ℝ Φ) (node v x)‖ ≤ M * tail 4 (partner v x)

def diagonal (v : Velocity) : RayPoint := (v,0,0)

def Vanishes (Φ : RayField) := ∀ v, Φ (diagonal v) = 0
def Flat (Φ : RayField) := ∀ v, fderiv ℝ Φ (diagonal v) = 0

theorem RayDecay.regular (h : RayDecay Φ M) : RegularField Φ :=
  fun _ _ => h.smooth.contDiffAt.of_le (by norm_num)

theorem RayDecay.diff (h : RayDecay Φ M) : Differentiable ℝ Φ :=
  h.smooth.differentiable (by norm_num)

theorem RayDecay.diff' (h : RayDecay Φ M) : Differentiable ℝ (fderiv ℝ Φ) :=
  (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl

theorem RayDecay.reserve_value (h : RayDecay Φ M) (v : Velocity) (x : Spin) :
    |Φ (node v x)| ≤ M * reserve v x :=
  (h.value _ _).trans (mul_le_mul_of_nonneg_left (tail_reserve _ _) h.nonneg)

theorem RayDecay.reserve_first (h : RayDecay Φ M) (v : Velocity) (x : Spin) :
    ‖fderiv ℝ Φ (node v x)‖ ≤ M * reserve v x :=
  (h.first _ _).trans (mul_le_mul_of_nonneg_left (tail_reserve _ _) h.nonneg)

theorem RayDecay.reserve_second (h : RayDecay Φ M) (v : Velocity) (x : Spin) :
    ‖fderiv ℝ (fderiv ℝ Φ) (node v x)‖ ≤ M * reserve v x :=
  (h.second _ _).trans (mul_le_mul_of_nonneg_left (tail_reserve _ _) h.nonneg)

@[simp] theorem node_zero (v : Velocity) (F : Frame) : node v (0,F) = diagonal v := by
  simp [node,diagonal]

theorem node_derivative (v : Velocity) (F : Frame) (t : ℝ) :
    HasDerivAt (fun r => node v (r,F)) (radialVector F) t := by
  have h₁ := (hasDerivAt_id' t).smul_const (ray F)
  have h₂ := (hasDerivAt_id' t).smul_const (side F)
  rw [one_smul] at h₁ h₂
  exact (hasDerivAt_const _ _).prodMk (h₁.prodMk h₂)

@[simp] theorem radialVector_norm (F : Frame) : ‖radialVector F‖ = 1 := by
  simp [radialVector,Prod.norm_def]

theorem node_increment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : RayPoint → E}
    (hg : Differentiable ℝ g) (hx : 0 < z₀.1)
    (he : ∀ r ∈ Ico (0:ℝ) z₀.1, ‖fderiv ℝ g (node v (r,z₀.2))‖ ≤ L) :
    ‖g (node v z₀) - g (diagonal v)‖ ≤ L*z₀.1 := by
  have hd (r : ℝ) := (hg _).hasFDerivAt.comp_hasDerivAt r (node_derivative v z₀.2 r)
  have hb (r) (hr : r ∈ Ico (0:ℝ) z₀.1) :
      ‖fderiv ℝ g (node v (r,z₀.2)) (radialVector z₀.2)‖ ≤ L := by
    simpa only [radialVector_norm,mul_one] using
      ContinuousLinearMap.le_of_opNorm_le _ (he _ hr) (radialVector z₀.2)
  simpa only [Function.comp_apply,node_zero,sub_zero,Prod.mk.eta] using
    norm_image_sub_le_of_norm_deriv_le_segment' (fun r _ => (hd r).hasDerivWithinAt)
      hb z₀.1 (right_mem_Icc.mpr hx.le)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
