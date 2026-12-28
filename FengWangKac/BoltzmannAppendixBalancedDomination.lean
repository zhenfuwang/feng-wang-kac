import FengWangKac.BoltzmannAppendixRecoilTest

/-! # Absolute domination of the paired Hessian before changing integration order -/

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

theorem balanced_dominated (hf : Datum f C s L) (hγ : VerySoft γ)
    (K : ℝ) (v : Velocity) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    DominatedForm v (balancedTest f γ K v ξ η) := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have h : RayDecay (baseline f) (64*M^2) := initial_projection.bound hf.smooth hj
  let a := testWeight K⁻¹ (bend f v ξ η) f v
  let b := K⁻¹ / f v
  refine ⟨(|a| * (256*M^2) + |b| * (27*(256*M^2))) + (|a| * (64*M^2) + |b| * (64*M^2)),
    fun θ hθ x hx => ?_⟩
  have hd := balanced_decay hf.smooth hj hθ
  have hg := hθ.gain_ge hγ
  have hl := hθ.gain_le hγ
  rw [balancedTest,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ gainFactor γ θ / 2)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ?_
    exact reserve_linear (hd.reserve_value v x)
      (hd.twice_bound (balanced_zero f θ) (balanced_flat hf.smooth θ) hγ v hx hξ hη)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hg)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ?_
  exact reserve_linear (h.reserve_value v x) (h.twice_fixed v x hξ hη)

theorem rawLift_continuous (hw : Weight f c C s A) (γ K : ℝ) (v ξ η : Velocity)
    {φ' : ℝ × Spin → ℝ} (hm : Continuous φ') {z : ℝ × Spin}
    (hc : cos (φ' z / 2) ≠ 0) (hr : 0 < z.2.1) :
    ContinuousAt (fun t => rawLift f γ K v ξ η t.2 (φ' t)) z := by
  have hf := hw.smooth.continuous
  have hg := hw.slope_diff.continuous
  have hh := bend_continuous hw
  simp only [rawLift,liftPrincipal,liftDrift,radialOne,radialTwo,shiftedScore_apply,lift,rotation,
    shiftRatio,raised,recoil,Real.tan_eq_sin_div_cos,spinTangent,twist,curvature,transverse]
  fun_prop (disch := first | exact hc | exact hr.ne' | positivity)

theorem balanced_continuous (hw : Weight f c C s A) (γ K : ℝ) (v ξ η : Velocity) :
    ContinuousOn (Function.uncurry (balancedTest f γ K v ξ η)) regularSites := by
  have hf := hw.smooth.continuous
  have hg := hw.slope_diff.continuous
  have hh := bend_continuous hw
  refine ContinuousOn.congr (f := fun z : ℝ × Spin => f (partner v z.2) *
    (gainFactor γ z.1 / 2 * (rawLift f γ K v ξ η z.2 z.1 + rawLift f γ K v ξ η z.2 (-z.1)) +
      (gainFactor γ z.1 - 1) * liftBase f K v ξ η (partner v z.2))) ?_
    (fun _ hx => balanced_formula hw _ _ _ _ _ _ hx.2)
  intro z hz
  have hc := (show FoldAngle z.1 from hz.1).half_pos
  have hp := rawLift_continuous hw γ K v ξ η continuous_fst (z := z) hc.ne' hz.2
  have hn := rawLift_continuous hw γ K v ξ η (φ' := fun t => -t.1) continuous_fst.neg
    (z := z) (by rw [neg_div,cos_neg];exact hc.ne') hz.2
  apply ContinuousAt.continuousWithinAt
  unfold gainFactor liftBase
  fun_prop (disch := first | exact hc.ne' | positivity)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
