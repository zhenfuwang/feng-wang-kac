import FengWangKac.BoltzmannSpinRemainder

/-! # Cancellation without differentiating the partner factor -/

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

def lowCost (a γ Λ L : ℝ) := 68*Λ*L^2*veilCost a γ

theorem lowCost_nonneg (a γ : ℝ) (hΛ : 0 ≤ Λ) (L : ℝ) : 0 ≤ lowCost a γ Λ L := by
  unfold lowCost
  exact mul_nonneg (by positivity) (veilCost_nonneg a γ)

theorem fixedIncrement_low (hγ : VerySoft γ) (hs : FoldAngle s) (hP : FactorBounds P a Λ)
    (hA : TestBound A L) (hB : SupBound B L) (v : Velocity) :
    |fixedIncrement γ P A B v s| ≤ lowCost a γ Λ L * sin s^2 := by
  have ht := hP.pos
  have hp := hP.smooth.continuous
  have ha := hA.smooth.continuous
  have hb := hB.continuous
  have hL := (spin_control hγ hP.temperature v (show 0 ≤ 2*Λ*L^2 by positivity)
    (show Continuous (spinLoss P A B v) by unfold spinLoss; fun_prop).measurable
    (fun x => (le_add_of_nonneg_left (abs_nonneg _)).trans
      (flux_bound hP hA.sup hB v s x))).2
  have hE := (shiftedError_control hγ hs hP hA hB v).2
  have hJ : |gainFactor γ s| ≤ 2 := (abs_of_pos (zero_lt_one.trans_le
    (hs.gain_ge hγ))).trans_le (hs.gain_le hγ)
  rw [fixedIncrement_eq hγ hP hA.sup hB,spinGain_shift hs γ v hp ha hb,
    shiftedGain_integral hγ hs hP hA hB,show ∀ a b c : ℝ,
      a*(b+c)-c = a*b+(a-1)*c from fun _ _ _ => by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hJ hE (abs_nonneg _) zero_le_two)
    (mul_le_mul (hs.gain_defect hγ) hL (abs_nonneg _) (by positivity))).trans_eq ?_
  unfold lowCost
  ring

def motion (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  P (partner v x) * B (partner v x - kick s x) * (A (v + kick s x) - A v)

theorem motion_eq (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) :
    motion P A B v s = fun x =>
      spinGain P A B v s x - spinGain P (fun _ => A v) B v s x := by
  funext x
  unfold motion spinGain
  ring

theorem motion_integrable (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) (s : ℝ) :
    Integrable (motion P A B v s) (spinLaw γ) := by
  rw [motion_eq]
  exact (gain_loss_integrable hγ hP hA hB v s).1.sub
    (gain_loss_integrable hγ hP (constant_test (hA.bound v)).sup hB v s).1

theorem fixedIncrement_split (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) (s : ℝ) :
    fixedIncrement γ P A B v s = fixedIncrement γ P (fun _ => A v) B v s +
      ∫ x, motion P A B v s x ∂spinLaw γ := by
  have hc := (constant_test (hA.bound v)).sup
  rw [fixedIncrement_eq hγ hP hA hB,fixedIncrement_eq hγ hP hc hB,motion_eq,
    integral_sub (gain_loss_integrable hγ hP hA hB v s).1
      (gain_loss_integrable hγ hP hc hB v s).1,
    show spinLoss P (fun _ => A v) B v = spinLoss P A B v from rfl]
  ring

theorem fixedIncrement_principal (hγ : VerySoft γ) (hs : FoldAngle s) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) :
    |fixedIncrement γ P A B v s - ∫ x, motion P A B v s x ∂spinLaw γ| ≤
      lowCost a γ Λ L * sin s^2 := by
  rw [fixedIncrement_split hγ hP hA hB,add_sub_cancel_right]
  exact fixedIncrement_low hγ hs hP (constant_test (hA.bound v)) hB v

end FengWangKac.Boltzmann
