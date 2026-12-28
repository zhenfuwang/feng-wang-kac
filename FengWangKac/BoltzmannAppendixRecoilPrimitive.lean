import FengWangKac.BoltzmannAppendixRecoilPath

/-! # The centered radial primitive and its exact derivative -/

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

theorem arc_control (hr : 0 ≤ r) (hz : J 0 = 0) (hc : ContinuousOn H (Icc 0 r))
    (hd : ∀ s ∈ Icc 0 r, ∃ d, HasDerivAt J d s ∧ |d| ≤ H s) :
    |J r| ≤ arcIntegral H r := by
  have hh (s) (hs : s ∈ Icc 0 r) : HasDerivAt J (deriv J s) s ∧ ‖deriv J s‖ ≤ H s := by
    obtain ⟨d,hi,hb⟩ := hd s hs
    rw [hi.deriv,Real.norm_eq_abs]
    exact ⟨hi,hb⟩
  have hi : IntegrableOn H (Ioc 0 r) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hb : ∀ᵐ s ∂volume.restrict (Ioc 0 r), ‖deriv J s‖ ≤ H s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hh s (Ioc_subset_Icc_self hs)).2
  have hj := hi.mono' (measurable_deriv J).aestronglyMeasurable hb
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := J)
    (fun s hs => (hh s (by rwa [uIcc_of_le hr] at hs)).1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr hj)
  rw [intervalIntegral.integral_of_le hr,hz,sub_zero] at he
  rw [← he,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hj.norm hi hb)

def centeredShift (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  shiftRatio f v x θ - 1 - slope f v (recoil θ x)

def centeredSpeed (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  shiftRatio f v x θ * slope f (raised v x θ) (recoilSpeed x θ) -
    slope f v (recoilSpeed x θ)

theorem centered_zero (hw : Weight f c C s A) (v : Velocity) (x : Spin) :
    centeredShift f v x 0 = 0 := by
  simp [centeredShift,shiftRatio,raised,recoil,(hw.pos v).ne']

theorem centered_derivative (hw : Weight f c C s A) (v : Velocity) (x : Spin)
    (hθ : θ ∈ Icc (0:ℝ) (π/2)) :
    HasDerivAt (centeredShift f v x) (centeredSpeed f v x θ) θ := by
  have h₁ := ((hw.diff _).hasFDerivAt.comp_hasDerivAt θ (raised_derivative v x hθ)).div_const (f v)
  have h₂ := (slope f v).hasFDerivAt.comp_hasDerivAt θ (recoil_derivative x hθ)
  have he := (h₁.sub_const 1).sub h₂
  convert he using 1
  unfold centeredSpeed shiftRatio slope
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp [(hw.pos _).ne']

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
