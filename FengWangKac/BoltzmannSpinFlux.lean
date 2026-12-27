import FengWangKac.BoltzmannFactorTaylor

/-! # Integrable fixed-angle terms of the translated collision operator -/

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

structure SupBound (A : Velocity → ℝ) (L : ℝ) : Prop where
  continuous : Continuous A
  bound : ∀ v, |A v| ≤ L

theorem SupBound.nonneg (h : SupBound A L) : 0 ≤ L := (abs_nonneg _).trans (h.bound 0)

theorem TestBound.sup (h : TestBound A L) : SupBound A L :=
  ⟨h.smooth.continuous,fun v => (Real.norm_eq_abs _).symm.trans_le (h.value v)⟩

theorem constant_test (h : |c| ≤ L) : TestBound (fun _ : Velocity => c) L := by
  have hl := (abs_nonneg c).trans h
  exact ⟨hl,contDiff_const,fun _ => by rwa [Real.norm_eq_abs],
    fun _ => by simpa using hl,fun v => by
      have he : fderiv ℝ (fun _ : Velocity => c) = fun _ => (0 : Velocity →L[ℝ] ℝ) := by
        funext y; exact (hasFDerivAt_const c y).fderiv
      rw [he,(hasFDerivAt_const (0 : Velocity →L[ℝ] ℝ) v).fderiv]
      exact (0 : Velocity →L[ℝ] Velocity →L[ℝ] ℝ).opNorm_le_bound hl
        (fun z => by rw [ContinuousLinearMap.zero_apply,norm_zero]; positivity)⟩

theorem Sums.Expected.control {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G H : X → ℝ} (h : Expected μ H C) (hm : Measurable G)
    (hb : ∀ x, |G x| ≤ H x) : Integrable G μ ∧ |∫ x, G x ∂μ| ≤ C := by
  have hi := h.integrable.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb x))
  exact ⟨hi,(abs_integral_le_integral_abs).trans
    ((integral_mono hi.abs h.integrable hb).trans h.le)⟩

theorem spin_control {F : Spin → ℝ} (hγ : VerySoft γ) (ha : 0 < a) (v : Velocity)
    (hC : 0 ≤ C) (hm : Measurable F)
    (he : ∀ x, |F x| ≤ C * (spinWeight x * veil a (partner v x))) :
    Integrable F (spinLaw γ) ∧ |∫ x, F x ∂spinLaw γ| ≤ C * veilCost a γ :=
  ((spin_veil hγ ha v).scale hC).control hm he

def spinGain (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  P (partner v x) * A (v+kick s x) * B (partner v x - kick s x)

def spinLoss (P A B : Velocity → ℝ) (v : Velocity) (x : Spin) :=
  P (partner v x) * A v * B (partner v x)

def spinFlux (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  spinGain P A B v s x - spinLoss P A B v x

def fixedIncrement (γ : ℝ) (P A B : Velocity → ℝ) (v : Velocity) (s : ℝ) :=
  ∫ x, spinFlux P A B v s x ∂spinLaw γ

theorem flux_continuous (hP : Continuous P) (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun z : Velocity × ℝ × Spin => spinFlux P A B z.1 z.2.1 z.2.2) := by
  unfold spinFlux spinGain spinLoss
  fun_prop

theorem flux_bound (hP : FactorBounds P a Λ) (hA : SupBound A L) (hB : SupBound B L)
    (v : Velocity) (s : ℝ) (x : Spin) :
    |spinGain P A B v s x| + |spinLoss P A B v x| ≤
      2*Λ*L^2 * (spinWeight x * veil a (partner v x)) := by
  have hl := hA.nonneg
  have ht := hP.pos
  have hv := veil_pos a (partner v x)
  have hb (y w : Velocity) : |P (partner v x)*A y*B w| ≤ Λ*L^2*veil a (partner v x) := by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul (hP.bound _) (hA.bound _) (abs_nonneg _)
      (by positivity)) (hB.bound _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (add_le_add (hb _ _) (hb _ _)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (spinWeight_one x)
    (show 0 ≤ Λ*L^2*veil a (partner v x) by positivity)
  linarith only [hh]

theorem gain_loss_integrable (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) (s : ℝ) :
    Integrable (spinGain P A B v s) (spinLaw γ) ∧ Integrable (spinLoss P A B v) (spinLaw γ) := by
  have hd := hP.smooth.continuous
  have he := hA.continuous
  have hf := hB.continuous
  have ht := hP.pos
  have hc : 0 ≤ 2*Λ*L^2 := by positivity
  constructor
  · exact (spin_control hγ hP.temperature v hc
      (show Continuous (spinGain P A B v s) by unfold spinGain; fun_prop).measurable
      (fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (flux_bound hP hA hB v s x))).1
  exact (spin_control hγ hP.temperature v hc
    (show Continuous (spinLoss P A B v) by unfold spinLoss; fun_prop).measurable
    (fun x => (le_add_of_nonneg_left (abs_nonneg _)).trans (flux_bound hP hA hB v s x))).1

theorem fixedIncrement_eq (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) (v : Velocity) (s : ℝ) :
    fixedIncrement γ P A B v s =
      (∫ x, spinGain P A B v s x ∂spinLaw γ) - ∫ x, spinLoss P A B v x ∂spinLaw γ := by
  obtain ⟨hi,hj⟩ := gain_loss_integrable hγ hP hA hB v s
  exact integral_sub hi hj

end FengWangKac.Boltzmann
