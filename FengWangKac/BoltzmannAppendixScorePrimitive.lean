import FengWangKac.BoltzmannAppendixLiftChoice

/-! # Differentiating the shifted score with its density ratio kept inside -/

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

theorem score_numerator (hw : Weight f c C s A) (v : Velocity) (x : Spin) (θ : ℝ) (d : Velocity) :
    shiftedScore f v x θ d = fderiv ℝ f (raised v x θ) d / f v := by
  rw [shiftedScore_apply,shiftRatio,slope,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp [(hw.pos _).ne']

theorem shiftedScore_derivative (hw : Weight f c C s A) (v : Velocity) (x : Spin)
    (d : Velocity) (ht : θ ∈ Icc (0:ℝ) (π/2)) :
    HasDerivAt (fun t => shiftedScore f v x t d)
      (shiftRatio f v x θ * bend f (raised v x θ) (recoilSpeed x θ) d) θ := by
  have hd := (hw.smooth.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hi := (hd _).hasFDerivAt.comp_hasDerivAt θ (raised_derivative v x ht)
  have hj := ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp_hasDerivAt θ hi).div_const (f v)
  simp_rw [score_numerator hw]
  convert hj using 1
  change _ = fderiv ℝ (fderiv ℝ f) (raised v x θ) (recoilSpeed x θ) d / f v
  rw [shiftRatio,bend,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp [(hw.pos _).ne']

theorem scoreChange_zero (hw : Weight f c C s A) (v : Velocity) (x : Spin) (d : Velocity) :
    scoreChange f v x 0 d = 0 := by
  simp [scoreChange,shiftedScore,shiftRatio,raised,recoil,(hw.pos v).ne']

theorem scoreChange_derivative (hw : Weight f c C s A) (v : Velocity) (x : Spin)
    (d : Velocity) (ht : θ ∈ Icc (0:ℝ) (π/2)) :
    HasDerivAt (fun t => scoreChange f v x t d)
      (shiftRatio f v x θ * bend f (raised v x θ) (recoilSpeed x θ) d) θ :=
  (shiftedScore_derivative hw v x d ht).sub_const (slope f v d)

theorem scoreRemainder_derivative (hw : Weight f c C s A) (v η : Velocity) (x : Spin)
    (ht : θ ∈ Icc (0:ℝ) (π/2)) :
    HasDerivAt (scoreRemainder f v η x)
      (shiftRatio f v x θ * bend f (raised v x θ) (recoilSpeed x θ) η -
        bend f v (recoilSpeed x θ) η) θ :=
  (scoreChange_derivative hw v x η ht).sub
    (((bend f v).flip η).hasFDerivAt.comp_hasDerivAt θ (recoil_derivative x ht))

theorem scoreRemainder_zero (hw : Weight f c C s A) (v η : Velocity) (x : Spin) :
    scoreRemainder f v η x 0 = 0 := by
  rw [scoreRemainder,scoreChange_zero hw]
  simp [recoil]

theorem arc_constant (ht : 0 ≤ θ) (a : ℝ) :
    arcIntegral (fun _ => a) θ = a*θ := by
  rw [arcIntegral,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht,sub_zero,mul_comm]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
