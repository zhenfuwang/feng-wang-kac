import FengWangKac.BoltzmannFisherPair

/-! # Comparison of the radial remainder and angular dissipation on each collision shell -/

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

def remainder (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  (γ / speed x.1)^2 * mismatch (product f f x.1) (product f f (after x))

def dissipation (f : Velocity → ℝ) (x : Event) :=
  (product f f x.1 + product f f (after x))/4 *
    ‖rotation f x.1 - rotation f (after x)‖^2

def sectionAt (P : Event → ℝ) (s : Shell) (z : Directions) :=
  P (eventOf (s,z))

theorem remainder_section (hf : PositiveDensity f) (γ : ℝ) (s : Shell) :
    sectionAt (remainder γ f) s =
      fun z => (γ/(s.2:ℝ))^2 * contrast (shellLog f s) z := by
  funext z
  simp only [sectionAt,remainder,eventOf,speed_atDirection,after,outgoing_atDirection,
    contrast,shell_exp hf]

theorem dissipation_section (hf : Datum f C a L) (s : Shell) :
    sectionAt (dissipation f) s =
      fun z => (2/(s.2:ℝ))^2 * iterated (shellLog f s) z := by
  funext z
  simp only [sectionAt,dissipation,eventOf,after,outgoing_atDirection,iterated,
    shell_exp hf.density,shell_angular hf,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hs : (s.2:ℝ) ≠ 0 := s.2.property.ne'
  field_simp

theorem circle_mul (b : Angular) (ha : 0 ≤ a) (P : Directions → ℝ) :
    circle b (fun z => a * P z) = ENNReal.ofReal a * circle b P := by
  unfold circle
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul ha,mul_left_comm]

theorem SphereGap.shell (h : SphereGap b Λ) (hγ : γ^2 ≤ 4*Λ)
    (hf : Datum f C a L) (s : Shell) :
    circle b (sectionAt (remainder γ f) s) ≤ circle b (sectionAt (dissipation f) s) := by
  rw [remainder_section hf.density,dissipation_section hf,circle_mul _ (sq_nonneg _),
    circle_mul _ (sq_nonneg _)]
  have hl : (γ/(s.2:ℝ))^2 ≤ (2/(s.2:ℝ))^2 * Λ := by
    rw [div_pow,div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hγ]) (sq_nonneg _)
  refine (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hl) _).trans ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
  exact mul_le_mul_left' (h _ (shell_smooth hf s) (shell_even f s)) _

end Fisher

end FengWangKac.Boltzmann
