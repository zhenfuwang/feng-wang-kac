import FengWangKac.BoltzmannAppendixLiftTaylor

/-! # Row variation along the displacement and interchange of the two contact directions -/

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

theorem bend_symmetry (hw : Weight f c C s A) (z ξ η : Velocity) :
    bend f z ξ η = bend f z η ξ := by
  have he := hw.smooth.contDiffAt (x := z) |>.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]) ξ η
  simp only [bend,ContinuousLinearMap.smul_apply,he]

theorem reverse_touch (hw : Weight f c C s A) (ha : BendTouch f C s K v ξ η) :
    BendTouch f C s K v η ξ :=
  ⟨ha.one,ha.gradient,ha.cap,ha.right,ha.left,(bend_symmetry hw v η ξ).trans ha.contact⟩

def rowCharge (f : Velocity → ℝ) (C s K B R : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :=
  shiftRatio f v x θ * rowGap f C s K ξ η (raised v x θ) + 4*B*R^3*x.1*θ

theorem rowCharge_symmetry (hw : Weight f c C s A) (K B R : ℝ)
    (v ξ η : Velocity) (x : Spin) :
    rowCharge f C s K B R v η ξ x = rowCharge f C s K B R v ξ η x := by
  funext t
  rw [rowCharge,rowCharge,rowGap,rowGap,shortage,shortage,bend_symmetry hw _ η ξ]

theorem rowCharge_nonneg (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (K : ℝ) (ξ η : Velocity) (ht : 0 ≤ θ) : 0 ≤ rowCharge f C s K B R v ξ η z₀ θ := by
  have hb := h.B_pos
  have hr := h.positive
  have hx := h.radius
  unfold rowCharge
  exact add_nonneg (mul_nonneg (shift_positive hw _ _ _).le (sqrt_nonneg _)) (by positivity)

theorem height_continuous (hw : Weight f c C s A) : Continuous (height C s f) :=
  continuous_const.sub (hw.smooth.continuous.log (fun v => (hw.pos v).ne'))

theorem shortage_continuous (hw : Weight f c C s A) (K : ℝ) (ξ η : Velocity) :
    Continuous (shortage f C s K ξ η) := by
  have hh := height_continuous hw
  have hb := bend_continuous hw
  unfold shortage
  fun_prop

theorem rowCharge_continuous (hw : Weight f c C s A) (K B R : ℝ) (v ξ η : Velocity) (x : Spin)
    (hr : r ≤ π/2) : ContinuousOn (rowCharge f C s K B R v ξ η x) (Icc 0 r) := by
  have hh := (height_continuous hw).comp_continuousOn (raised_continuous v x hr)
  have hd := (shortage_continuous hw K ξ η).comp_continuousOn (raised_continuous v x hr)
  have hp := shiftRatio_continuous hw v x hr
  unfold rowCharge rowGap
  fun_prop

theorem bendPayment_continuous (hw : Weight f c C s A) (K : ℝ) (v ξ η : Velocity) (x : Spin)
    (hr : r ≤ π/2) : ContinuousOn (bendPayment f C s K v ξ η x) (Icc 0 r) :=
  ((shiftRatio_continuous hw v x hr).mul
    ((shortage_continuous hw K ξ η).comp_continuousOn (raised_continuous v x hr))).div_const _

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
