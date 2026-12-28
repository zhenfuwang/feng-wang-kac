import FengWangKac.BoltzmannAppendixRotatingCore

/-! # Regularity of the recoil path through angle zero -/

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

theorem half_cosine (hs : s ∈ Icc (0:ℝ) (π/2)) : 1/2 ≤ cos (s/2) := by
  rcases hs.1.eq_or_lt with h|h
  · rw [← h]
    norm_num
  exact (show FoldAngle s from ⟨h,hs.2⟩).half_lower

def recoilSpeed (x : Spin) (s : ℝ) :=
  (1 / cos (s/2)^2 * (1/2)) • spinTangent x

theorem recoil_derivative (x : Spin) (hs : s ∈ Icc (0:ℝ) (π/2)) :
    HasDerivAt (fun t => recoil t x) (recoilSpeed x s) s := by
  have hp : 0 < cos (s/2) := by linarith [half_cosine hs]
  have h : HasDerivAt (fun t : ℝ => t/2) (1/2) s := (hasDerivAt_id' s).div_const _
  exact ((Real.hasDerivAt_tan hp.ne').comp s h).smul_const (spinTangent x)

theorem recoil_speed_le (hx : 0 < z₀.1) (hs : s ∈ Icc (0:ℝ) (π/2)) :
    ‖recoilSpeed z₀ s‖ ≤ 2*z₀.1 := by
  rw [recoilSpeed,norm_smul,Real.norm_of_nonneg (by positivity),spinTangent,spoke_norm,abs_of_pos hx]
  apply mul_le_mul_of_nonneg_right _ hx.le
  have hh := half_cosine hs
  have hp : 0 < cos (s/2) := by linarith
  field_simp
  nlinarith only [hh]

theorem raised_derivative (v : Velocity) (x : Spin) (hs : s ∈ Icc (0:ℝ) (π/2)) :
    HasDerivAt (raised v x) (recoilSpeed x s) s := (recoil_derivative x hs).const_add v

theorem raised_continuous (v : Velocity) (x : Spin) (hr : r ≤ π/2) :
    ContinuousOn (raised v x) (Icc 0 r) :=
  fun _ hs => (raised_derivative v x (Icc_subset_Icc_right hr hs)).continuousAt.continuousWithinAt

theorem shiftRatio_continuous (hw : Weight f c C s A) (v : Velocity) (x : Spin) (hr : r ≤ π/2) :
    ContinuousOn (shiftRatio f v x) (Icc 0 r) :=
  (hw.smooth.continuous.comp_continuousOn (raised_continuous v x hr)).div_const _

theorem shiftGap_continuous (hw : Weight f c C s A) (K : ℝ) (v : Velocity) (x : Spin)
    (hr : r ≤ π/2) : ContinuousOn (shiftGap f K v x) (Icc 0 r) :=
  ((hw.slope_diff.continuous.comp_continuousOn (raised_continuous v x hr)).sub
    continuousOn_const).norm.div_const _

theorem shiftPayment_continuous (hw : Weight f c C s A) (K : ℝ) (v : Velocity) (x : Spin)
    (hr : r ≤ π/2) : ContinuousOn (shiftPayment f K v x) (Icc 0 r) := by
  have hp := shiftRatio_continuous hw v x hr
  have hd := shiftGap_continuous hw K v x hr
  have hl := hp.log (fun t _ => (shift_positive hw v x t).ne')
  simp only [show shiftPayment f K v x = fun t => (shiftRatio f v x t * log (shiftRatio f v x t) -
    shiftRatio f v x t + 1 + shiftRatio f v x t * shiftGap f K v x t ^ 2)/2 by
      funext t; simp [shiftPayment,payment,ell]]
  fun_prop

theorem shiftCost_continuous (hw : Weight f c C s A) (K R : ℝ) (v : Velocity) (x : Spin)
    (hr : r ≤ π/2) : ContinuousOn (shiftCost f K R v x) (Icc 0 r) := by
  have hp := shiftRatio_continuous hw v x hr
  have hd := shiftGap_continuous hw K v x hr
  unfold shiftCost surcharge
  fun_prop

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
