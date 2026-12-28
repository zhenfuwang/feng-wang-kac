import FengWangKac.BoltzmannAppendixSpokeRates

/-! # Regularity of first derivatives in the two systems of coordinates -/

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

theorem Along.pair {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {d : RayPoint}
    {P : RayPoint → E} {Q : RayPoint → G} {p : E} {q : G}
    (h : Along y d P p) (h' : Along y d Q q) :
    Along y d (fun z => (P z,Q z)) (p,q) := by
  refine ⟨h.diff.prodMk h'.diff,?_⟩
  rw [h.diff.fderiv_prodMk h'.diff,ContinuousLinearMap.prod_apply,h.value,h'.value]

theorem steer_along (v ξ η : Velocity) (hx : 0 < z₀.1) :
    Along (node v z₀) (steerVector η (node v z₀)) (steerVector ξ)
      (0,0,z₀.1⁻¹ • curvature z₀.2 ξ η) :=
  (Along.const _ _ _).pair ((Along.const _ _ _).pair (steer_motion v ξ η hx))

theorem normal_fixed (ξ η : Velocity) (hy : y.2.1 ≠ 0) :
    Along y (translate η) (normalRatio ξ) 0 := by
  have he := along_first y (translate η)
  refine ((he.inner_left ξ).div he.norm_sq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).replace ?_
  simp [translate]

theorem steer_fixed (ξ η : Velocity) (hy : y.2.1 ≠ 0) :
    Along y (translate η) (steerVector ξ) 0 := by
  have he := along_first y (translate η)
  have hi := along_second y (translate η)
  have hs : Along y (translate η) (sideRatio ξ) 0 := by
    refine ((hi.inner_left ξ).div he.norm_sq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).replace ?_
    simp [translate]
  have hc := ((normal_fixed ξ η hy).smul hi).sub (hs.smul he)
  refine ((Along.const _ _ ξ).pair ((Along.const _ _ ξ).pair hc)).replace ?_
  simp [translate]

theorem regular_fixed (hΦ : ContDiff ℝ 2 Φ) (ξ : Velocity) :
    RegularField (fixed Φ ξ) := by
  intro y _
  exact ((hΦ.fderiv_right (m := 1) (by norm_num)).contDiffAt).clm_apply contDiffAt_const

theorem regular_moving (hΦ : ContDiff ℝ 2 Φ) (γ : ℝ) (ξ : Velocity) :
    RegularField (moving Φ γ ξ) := by
  intro y hy
  have hp : ContDiffAt ℝ 1 (fun x : RayPoint => x.2.1) y := by fun_prop
  have hq : ContDiffAt ℝ 1 (fun x : RayPoint => x.2.2) y := by fun_prop
  have ha : ContDiffAt ℝ 1 (normalRatio ξ) y :=
    (contDiffAt_const.inner ℝ hp).div (hp.norm_sq ℝ) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  have hb : ContDiffAt ℝ 1 (sideRatio ξ) y :=
    (contDiffAt_const.inner ℝ hq).div (hp.norm_sq ℝ) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  have ht : ContDiffAt ℝ 1 (steerVector ξ) y :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk ((ha.smul hq).sub (hb.smul hp)))
  have hd := (hΦ.fderiv_right (m := 1) (by norm_num)).contDiffAt (x := y)
  exact (hd.clm_apply ht).add ((contDiffAt_const.mul ha).mul
    (hΦ.contDiffAt.of_le (by norm_num)))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
