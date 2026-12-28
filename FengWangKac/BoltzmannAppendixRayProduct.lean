import FengWangKac.BoltzmannAppendixDraftJet

/-! # First and mixed directional derivatives of a sampled product -/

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

theorem projected_along (P : Projection) (y d : RayPoint) : Along y d P (P d) :=
  ⟨P.differentiableAt,by rw [P.hasFDerivAt.fderiv]⟩

theorem rayProduct_smooth (hf : ContDiff ℝ 2 f) (P Q : Projection) :
    ContDiff ℝ 2 (rayProduct f P Q) :=
  (hf.comp P.contDiff).mul (hf.comp Q.contDiff)

theorem rayProduct_first (hf : Differentiable ℝ f) (P Q : Projection) (y d : RayPoint) :
    fderiv ℝ (rayProduct f P Q) y d = fderiv ℝ f (P y) (P d) * f (Q y) +
      f (P y) * fderiv ℝ f (Q y) (Q d) :=
  (((projected_along P y d).comp (hf _)).mul ((projected_along Q y d).comp (hf _))).value

theorem projected_derivative (hf : Differentiable ℝ (fderiv ℝ f))
    (P : Projection) (y d e : RayPoint) :
    Along y d (fun z => fderiv ℝ f (P z) (P e)) (fderiv ℝ (fderiv ℝ f) (P y) (P d) (P e)) :=
  (((projected_along P y d).comp (hf _)).clm (Along.const y d (P e))).replace
    (by rw [map_zero,add_zero])

theorem rayProduct_second (hf : ContDiff ℝ 2 f) (P Q : Projection) (y d e : RayPoint) :
    fderiv ℝ (fderiv ℝ (rayProduct f P Q)) y d e =
      fderiv ℝ (fderiv ℝ f) (P y) (P d) (P e) * f (Q y) +
      fderiv ℝ f (P y) (P e) * fderiv ℝ f (Q y) (Q d) +
      (fderiv ℝ f (P y) (P d) * fderiv ℝ f (Q y) (Q e) +
        f (P y) * fderiv ℝ (fderiv ℝ f) (Q y) (Q d) (Q e)) := by
  have hd := hf.differentiable (by norm_num)
  have he := (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have ha := (projected_derivative he P y d e).mul ((projected_along Q y d).comp (hd _))
  have hb := ((projected_along P y d).comp (hd _)).mul (projected_derivative he Q y d e)
  have hh := ((derivative_along (rayProduct_smooth hf P Q) y d).clm (Along.const y d e)).value
  simp only [map_zero,add_zero] at hh
  simp_rw [rayProduct_first hd P Q] at hh
  exact hh.symm.trans (ha.add hb).value

theorem relative_first (hf : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (P Q : Projection) (y d : RayPoint) :
    fderiv ℝ (rayProduct f P Q) y d =
      rayProduct f P Q y * pairSlope f (P y) (Q y) (P d) (Q d) := by
  rw [rayProduct_first hf]
  simp only [rayProduct,pairSlope,slope,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have h₁ := hp (P y)
  have h₂ := hp (Q y)
  field_simp

theorem relative_second (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (P Q : Projection) (y d e : RayPoint) :
    fderiv ℝ (fderiv ℝ (rayProduct f P Q)) y d e =
      rayProduct f P Q y * pairBend f (P y) (Q y) (P d) (Q d) (P e) (Q e) := by
  rw [rayProduct_second hf]
  simp only [rayProduct,pairBend,bend,slope,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have h₁ := hp (P y)
  have h₂ := hp (Q y)
  field_simp
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
