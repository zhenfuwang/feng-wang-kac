import FengWangKac.BoltzmannAppendixSmallAngles

/-! # Joint continuity of the contact integrands away from radial degeneracy -/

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

def regularSites := {z : ℝ × Spin | FoldAngle z.1 ∧ 0 < z.2.1}

theorem regularSites_meas : MeasurableSet regularSites :=
  (measurable_fst measurableSet_Ioc).inter (measurable_snd.fst measurableSet_Ioi)

theorem sites_full (hb : b.Folded) (γ : ℝ) :
    ∀ᵐ z ∂(angleMeasure b).prod (spinLaw γ), z ∈ regularSites :=
  (Measure.quasiMeasurePreserving_fst.ae (angleMeasure_range hb)).and
    (Measure.quasiMeasurePreserving_snd.ae (spinLaw_pos γ))

theorem bend_continuous (hw : Weight f c C s A) : Continuous (bend f) := by
  have hd := (hw.smooth.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl
  exact (hw.smooth.continuous.inv₀ (fun x => (hw.pos x).ne')).smul hd

theorem shifted_continuous (hw : Weight f c C s A) (γ K : ℝ) (v ξ : Velocity) :
    ContinuousOn (Function.uncurry (shiftedTest f γ K v ξ)) regularSites := by
  intro z hz
  have hc := (show FoldAngle z.1 from hz.1).half_pos
  have hr : 0 < z.2.1 := hz.2
  have hf := hw.smooth.continuous
  have hg := hw.slope_diff.continuous
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun t : ℝ × Spin => shiftedTest f γ K v ξ t.1 t.2) z
  simp only [shiftedTest,baseForm,shiftForm,radialOne,shiftTurn,
    shiftRatio,raised,gainFactor,recoil,Real.tan_eq_sin_div_cos,spinTangent,twist]
  fun_prop (disch := first | exact hc.ne' | exact hr.ne' | positivity)

theorem second_continuous (hw : Weight f c C s A) (γ K : ℝ) (v ξ η : Velocity) :
    ContinuousOn (Function.uncurry (secondForm f γ K v ξ η)) regularSites := by
  intro z hz
  have hr : 0 < z.2.1 := hz.2
  have hf := hw.smooth.continuous
  have hg := hw.slope_diff.continuous
  have hh := bend_continuous hw
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun t : ℝ × Spin => secondForm f γ K v ξ η t.1 t.2) z
  simp only [secondForm,secondBracket,secondError,mixedError,defect,
    radialOne,radialTwo,transportError,acceleration,curvature,transverse,ratio,gainRatio,
    gainOne,slopeGain,pairSlope,bendGain,pairBend,leftJet,rightJet,outgoingJet,twist,post,other]
  fun_prop (disch := first | exact hr.ne' | positivity)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
