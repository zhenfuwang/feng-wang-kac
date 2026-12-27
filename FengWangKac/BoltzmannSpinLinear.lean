import FengWangKac.BoltzmannSpinFlux

/-! # Vanishing of the first variation in the outgoing frame -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}

def shiftedGain (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  P (partner v x + recoil s x) * A (v+recoil s x) * B (partner v x)

def shiftedLinear (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  (fderiv ℝ P (partner v x) (recoil s x) * A v +
    P (partner v x) * fderiv ℝ A v (recoil s x)) * B (partner v x)

def shiftedError (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  shiftedGain P A B v s x - spinLoss P A B v x - shiftedLinear P A B v s x

theorem spinGain_shift (hs : FoldAngle s) (γ : ℝ) (v : Velocity)
    (hP : Continuous P) (hA : Continuous A) (hB : Continuous B) :
    (∫ x, spinGain P A B v s x ∂spinLaw γ) =
      gainFactor γ s * ∫ x, shiftedGain P A B v s x ∂spinLaw γ := by
  have h := gain_formula hs.half_pos γ v (F := fun y =>
    P (y.1 + y.2) * A (v+y.2) * B y.1) (by fun_prop)
  simp only [sub_add_cancel] at h
  exact h

theorem shiftedLinear_continuous (hP : FactorBounds P a Λ)
    (hA : TestBound A L) (hB : SupBound B L) (v : Velocity) (s : ℝ) :
    Continuous (shiftedLinear P A B v s) := by
  have hp := hP.smooth.continuous
  have hd := hP.smooth.continuous_fderiv (by norm_num)
  have hb := hB.continuous
  have ha := hA.smooth.continuous
  unfold shiftedLinear
  fun_prop

theorem shiftedLinear_zero (hP : FactorBounds P a Λ)
    (hA : TestBound A L) (hB : SupBound B L) (γ : ℝ) (v : Velocity) (s : ℝ) :
    (∫ x, shiftedLinear P A B v s x ∂spinLaw γ) = 0 := by
  obtain ⟨T,hT,h₁,h₂⟩ := transverse_flip γ
  have h := integral_preserving hT (shiftedLinear_continuous hP hA hB v s).aestronglyMeasurable
  have he (x) : shiftedLinear P A B v s (T x) = -shiftedLinear P A B v s x := by
    simp only [shiftedLinear,recoil,h₁,h₂,smul_neg,map_neg]
    ring
  simp only [he,integral_neg] at h
  linarith

theorem shiftedLinear_integrable (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : TestBound A L) (hB : SupBound B L) (v : Velocity) (s : ℝ) :
    Integrable (shiftedLinear P A B v s) (spinLaw γ) := by
  have hl := hA.nonneg
  have ht := hP.pos
  refine (spin_control hγ hP.temperature v
    (show 0 ≤ 2*Λ*L^2*|tan (s/2)| by positivity)
    (shiftedLinear_continuous hP hA hB v s).measurable ?_).1
  intro x
  have hv := veil_pos a (partner v x)
  have hr := ((fderiv ℝ A v).le_opNorm (recoil s x)).trans
    (mul_le_mul_of_nonneg_right (hA.first v) (norm_nonneg _))
  rw [Real.norm_eq_abs] at hr
  rw [shiftedLinear,abs_mul]
  refine (mul_le_mul (abs_add_le _ _) (hB.bound _) (abs_nonneg _) (by positivity)).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul (hP.linear _ _) (hA.sup.bound _) (abs_nonneg _) (by positivity))
    (mul_le_mul (hP.bound _) hr (abs_nonneg _) (by positivity))) hl).trans ?_
  rw [recoil,spinTangent,norm_smul,Real.norm_eq_abs,spoke_norm]
  have he := mul_le_mul_of_nonneg_left (spinWeight_abs x)
    (show 0 ≤ Λ*L^2*|tan (s/2)| * veil a (partner v x) by positivity)
  linarith only [he]

end FengWangKac.Boltzmann
