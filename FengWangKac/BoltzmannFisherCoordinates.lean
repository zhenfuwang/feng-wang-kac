import FengWangKac.BoltzmannFisherVelocity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Quadratic bounds and integration by parts for each score component -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

open Higher

def entry (f : Velocity → ℝ) (i : Fin 3) := Bernstein.D (basis i) (logDensity f)

def diagonal (f : Velocity → ℝ) (i : Fin 3) := Bernstein.D (basis i) (entry f i)

theorem entry_apply (f : Velocity → ℝ) (i : Fin 3) (v : Velocity) :
    entry f i v = logGradient f v i := by
  rw [entry,← Bernstein.gradient_inner]
  simp [basis,EuclideanSpace.inner_single_right,logGradient]

theorem entry_smooth (hf : Datum f C a L) (i : Fin 3) : ContDiff ℝ 1 (entry f i) :=
  (hf.logarithm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem entry_bound (hf : Datum f C a L) (i : Fin 3) (v : Velocity) :
    |entry f i v| ≤ L * linearEnergy v := by
  rw [entry,← Bernstein.gradient_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_basis,mul_one]
  exact score_bound hf.control v

theorem diagonal_test (hf : Datum f C a L) (i : Fin 3) : QuadraticTest (diagonal f i) L := by
  have hc := (entry_smooth hf i).continuous_fderiv le_rfl
  refine ⟨(hc.clm_apply continuous_const).measurable,hf.nonneg,fun v => ?_⟩
  have hd := (hf.logarithm.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  change ‖fderiv ℝ (Bernstein.D (basis i) (logDensity f)) v (basis i)‖ ≤ _
  rw [← evaluate_second hd]
  have he := (fderiv ℝ (fderiv ℝ (logDensity f)) v).le_opNorm₂ (basis i) (basis i)
  rw [norm_basis,mul_one,mul_one] at he
  exact he.trans ((hf.second v).trans_eq (by rw [bracket_sq]; rfl))

theorem Domain.diagonal (hg : Domain g) (hf : Datum f C a L) (i : Fin 3) :
    Integrable (fun v => Fisher.diagonal f i v * g v) := by
  have ht := diagonal_test hf i
  exact hg.weighted ht.measurable ht.nonneg fun v => (Real.norm_eq_abs _).symm.le.trans (ht.bound v)

theorem Domain.entry (hg : Domain g) (hf : Datum f C a L) (i : Fin 3) :
    Integrable (fun v => Fisher.entry f i v * fderiv ℝ g v (basis i)) :=
  hg.directional (entry_smooth hf i).continuous.measurable hf.nonneg (entry_bound hf i) (norm_basis i)

theorem coordinate_parts (hf : Datum f C a L) (hg : Domain g) (i : Fin 3) :
    (∫ v, entry f i v * fderiv ℝ g v (basis i)) = -∫ v, diagonal f i v * g v :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hg.diagonal hf i) (hg.entry hf i)
    (hg.weighted (entry_smooth hf i).continuous.measurable hf.nonneg (entry_bound hf i))
    ((entry_smooth hf i).differentiable le_rfl) hg.diff

end Fisher

end FengWangKac.Boltzmann
