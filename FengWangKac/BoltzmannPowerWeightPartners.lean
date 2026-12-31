import FengWangKac.BoltzmannPowerWeightPenalty

/-! # A partner integral with separate estimates at short and long relative speeds -/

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
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
open Weighted
variable {X₀ Y₀ : ℝ}

def partnerPrice (γ : ℝ) (f : Velocity → ℝ) (v w : Velocity) :=
  Relaxation.weight (2*(j₀+1)) f w + (speed (v,w) ^ (reduced γ+2)) ^ 2 * f w

def partnerMean (γ : ℝ) (f : Velocity → ℝ) :=
  Relaxation.moment (2*(j₀+1)) f + Relaxation.radialCost (reduced γ) (cubicCap f)

theorem partner_expected (hf : Datum f C a L) (hγ : VerySoft γ) (v : Velocity) :
    Expected volume (partnerPrice j₀ γ f v) (partnerMean j₀ γ f) := by
  have hh : Expected volume (Relaxation.weight (2*(j₀+1)) f) (Relaxation.moment (2*(j₀+1)) f) :=
    ⟨Relaxation.weight_int hf.slice (by omega),le_rfl⟩
  have hB : Expected volume (fun z => f z^3) (cubicCap f) :=
    cubic_of_energy hf.slice ⟨amplitude_energy_int hf.slice,le_rfl⟩
  exact hh.add (Relaxation.singular_mean hf.density hf.smooth.continuous.measurable
    (reduced_soft hγ) hB v)

def factor := degree j₀ * 3^(j₀+1)

theorem factor_pos : 0 < factor j₀ := mul_pos (degree_pos _) (by positivity)

theorem close (hs : speed (v,w) ≤ 1) :
    allowance j₀ (v,w) ≤ factor j₀ * weight j₀ v := by
  have hn := Weighted.size_near hs
  change pairSize (v,w)^2 ≤ 9 * linearEnergy v^2 at hn
  have hh : pairSize (v,w) ≤ 3 * linearEnergy v := by
    have hv := linearEnergy_pos v
    nlinarith only [hn,hv,pairSize_pos (v,w)]
  rw [allowance,factor,weight,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pairSize_pos _).le hh _) (degree_pos _).le

theorem far (v w : Velocity) :
    allowance j₀ (v,w) ≤ factor j₀ * weight j₀ v * bracket w^(2*(j₀+1)) := by
  have hh : pairSize (v,w) ≤ linearEnergy v * (bracket w)^2 := by
    simp only [pairSize,energy,linearEnergy,bracket_sq]
    linarith only [mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]
  have hd : degree j₀ ≤ factor j₀ :=
    le_mul_of_one_le_right (degree_pos j₀).le (one_le_pow₀ (by norm_num))
  rw [allowance,weight,pow_mul,mul_assoc,← mul_pow]
  exact mul_le_mul hd (pow_le_pow_left₀ (pairSize_pos _).le hh _)
    (pow_nonneg (pairSize_pos _).le _) (factor_pos _).le

def pairMultiplier (γ : ℝ) (p : Pair) := speed p ^ γ * penalty j₀ p * speed p ^ 2

theorem multiplier_identity (γ : ℝ) (p : Pair) :
    pairMultiplier j₀ γ p = allowance j₀ p * (speed p ^ γ * speed p) := by
  rw [pairMultiplier,mul_assoc,penalty_speed,mul_left_comm]

theorem multiplier_near (γ : ℝ) (hh : speed (v,w) ≤ 1) :
    pairMultiplier j₀ γ (v,w) ≤
      factor j₀ * weight j₀ v * (speed (v,w) ^ (reduced γ+2))^2 := by
  have hn := weight_pos j₀ v
  have hm := factor_pos j₀
  rcases (speed_nonneg (v,w)).eq_or_lt with hz|hz
  · rw [pairMultiplier,← hz,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  have he : speed (v,w)^γ * speed (v,w) = (speed (v,w) ^ (reduced γ+2))^2 := by
    rw [← Real.rpow_natCast (speed (v,w) ^ (reduced γ+2)) 2,← Real.rpow_mul hz.le,
      show (reduced γ+2)*↑(2:ℕ) = γ+1 by unfold reduced; push_cast; ring,
      Real.rpow_add hz,Real.rpow_one]
  rw [multiplier_identity,he]
  exact mul_le_mul_of_nonneg_right (close j₀ hh) (sq_nonneg _)

theorem multiplier_far (hγ : VerySoft γ) (hh : 1 ≤ speed (v,w)) :
    pairMultiplier j₀ γ (v,w) ≤ factor j₀ * weight j₀ v * bracket w^(2*(j₀+1)) := by
  have hs := zero_lt_one.trans_le hh
  have he : speed (v,w)^γ * speed (v,w) ≤ 1 := by
    rw [← Real.rpow_add_one hs.ne']
    exact Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith [hγ.2])
  rw [multiplier_identity]
  exact (mul_le_of_le_one_right (allowance_pos _ _).le he).trans (far j₀ v w)

theorem partner_pointwise (hf : PositiveDensity f) (hγ : VerySoft γ) (v w : Velocity) :
    pairMultiplier j₀ γ (v,w) * f w ≤ factor j₀ * weight j₀ v * partnerPrice j₀ γ f v w := by
  have hv := weight_pos j₀ v
  have hh' := factor_pos j₀
  have hw := hf.pos w
  have ha := Relaxation.weight_nonneg hf (2*(j₀+1)) w
  rw [partnerPrice,mul_add]
  rcases le_total (speed (v,w)) 1 with hh|hh
  · exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right (multiplier_near j₀ γ hh) hw.le).trans_eq (mul_assoc _ _ _))
  exact le_add_of_le_of_nonneg
    ((mul_le_mul_of_nonneg_right (multiplier_far j₀ hγ hh) hw.le).trans_eq
      (mul_assoc _ _ _)) (by positivity)

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
