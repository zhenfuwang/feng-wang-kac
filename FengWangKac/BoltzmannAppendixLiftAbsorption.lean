import FengWangKac.BoltzmannAppendixLiftPayment

/-! # Closing the paired small-angle Hessian estimate on the shifted path -/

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

theorem lift_absorption (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (hγ : VerySoft γ) (T : ℝ) :
    Absorption r T (liftBudget B R) (liftedTest f γ K v ξ η z₀) := by
  have hp := bendPayment_continuous hw K v ξ η z₀ h.angle
  have hh := rowCharge_continuous hw K B R v ξ η z₀ h.angle
  refine ⟨fun t => 24*rowCharge f C s K B R v ξ η z₀ t,pathPayment f C s K B R v ξ η z₀,
    continuousOn_const.mul hh,?_,fun _ ht => h.path_bound hw ha hγ ht,
    fun _ ht _ ha' => h.charge_payment hw ha ht ha'.1⟩
  unfold pathPayment
  fun_prop

theorem lifted_control (hw : Weight f c C s A) (hg : ScoreSize f L)
    (ha : BendTouch f C s K v ξ η) (hγ : VerySoft γ) (M : ℝ)
    (hz : ζ ∈ Ioc (0:ℝ) 1)
    (hc : ∀ v : Velocity, ∀ x : Spin, ∀ θ ∈ Icc 0 (aperture ζ v),
      2 * (recoilScale c C s A L * spanSize v x)^2 * θ ≤ s/2 * bracket (partner v x)^2) :
    liftControl f γ K M ζ (recoilPrice C s (recoilScale c C s A L)) v ξ η := by
  intro x hx
  have hN : 0 ≤ recoilScale c C s A L := by
    unfold recoilScale
    linarith only [scale_one hw,hg.nonneg]
  have h := lift_choice hw hg hz hc v hx
  exact ((lift_absorption h hw ha hγ _).scale (hw.pos _).le).increase (recoil_price hw hN v x)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
