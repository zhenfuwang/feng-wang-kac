import FengWangKac.BoltzmannSplitError

/-! # Sharp-order geometric loss in the cubic Fourier distance -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

theorem cubic_side {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hle : x ≤ y)
    (he : x^2 = y^2*u) :
    y^3*u^2 ≤ x^3 ∧ x^3 ≤ y^3*u*(1+u)/2 := by
  have h₁ := mul_le_mul_of_nonneg_right hle (pow_nonneg hx 3)
  have h₂ := mul_nonneg (sq_nonneg x) (sq_nonneg (y-x))
  have h₃ := congrArg (· ^ 2) he
  have h₄ := congrArg (· * y^2) he
  constructor
  · apply le_of_mul_le_mul_left _ hy
    linarith only [h₁,h₃]
  apply le_of_mul_le_mul_left _ hy
  linarith only [h₂,h₃,h₄]

def splitCubes (ξ : Velocity) (σ : Direction) :=
  ‖(splitFreq ξ σ).1‖^3 + ‖(splitFreq ξ σ).2‖^3

theorem cubic_geometry (ξ : Velocity) (σ : Direction) :
    ‖ξ‖^3*(1-angularSpread (freqAxis ξ) σ/2) ≤ splitCubes ξ σ ∧
    splitCubes ξ σ ≤ ‖ξ‖^3*(1-angularSpread (freqAxis ξ) σ/4) := by
  by_cases h : ξ = 0
  · simp [h,splitCubes,split_components]
  have hn := norm_pos_iff.mpr h
  have he := split_energy ξ σ
  have h₁ : ‖(splitFreq ξ σ).1‖ ≤ ‖ξ‖ := by
    nlinarith only [hn,he,sq_nonneg ‖(splitFreq ξ σ).2‖]
  have h₂ : ‖(splitFreq ξ σ).2‖ ≤ ‖ξ‖ := by
    nlinarith only [hn,he,sq_nonneg ‖(splitFreq ξ σ).1‖]
  have hp := cubic_side (norm_nonneg _) hn h₁ (split_norm_left ξ σ)
  have hm := cubic_side (norm_nonneg _) hn h₂ (split_norm_right ξ σ)
  unfold splitCubes angularSpread
  constructor <;> linarith only [hp.1,hp.2,hm.1,hm.2]

theorem splitCubes_integrable (hb : b.Cutoff) (ξ : Velocity) :
    Integrable (splitCubes ξ) (angleLaw b (freqAxis ξ)) := by
  have h := split_continuous ξ
  exact angle_integrable hb _ ((h.fst.norm.pow 3).add (h.snd.norm.pow 3))

theorem cubic_average (hb : b.Cutoff) (ξ : Velocity) :
    let G := ∫ σ, splitCubes ξ σ ∂angleLaw b (freqAxis ξ)
    ‖ξ‖^3*(1-b.variance/2) ≤ G ∧ G ≤ ‖ξ‖^3*(1-b.variance/4) := by
  haveI := angleLaw_prob hb (freqAxis ξ)
  have hi := spread_integrable hb (freqAxis ξ)
  have hh (c : ℝ) : Integrable (fun σ => ‖ξ‖^3*(1-angularSpread (freqAxis ξ) σ/c))
      (angleLaw b (freqAxis ξ)) :=
    ((integrable_const (1:ℝ)).sub (hi.div_const c)).const_mul _
  have he (c : ℝ) : (∫ σ, ‖ξ‖^3*(1-angularSpread (freqAxis ξ) σ/c)
      ∂angleLaw b (freqAxis ξ)) = ‖ξ‖^3*(1-b.variance/c) := by
    rw [integral_const_mul,integral_sub (integrable_const _) (hi.div_const c),
      integral_div,spread_mean hb]
    simp
  exact ⟨(he 2).symm.trans_le (integral_mono (hh 2) (splitCubes_integrable hb ξ)
    (fun σ => (cubic_geometry ξ σ).1)),
    (integral_mono (splitCubes_integrable hb ξ) (hh 4)
      (fun σ => (cubic_geometry ξ σ).2)).trans_eq (he 4)⟩

end FengWangKac.Boltzmann
