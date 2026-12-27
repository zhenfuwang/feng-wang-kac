import FengWangKac.BoltzmannOuterGain

/-! # A three-halves power of the pair energy for squared log flux -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums

theorem radial_alternative (hγ : VerySoft γ) (hr : 0 ≤ r) (hm : 1 ≤ m) :
    radialFactor γ r ≤ √m ∨ m*r^2*radialFactor γ r ≤ √m := by
  have hp := one_pos.trans_le hm
  rcases le_or_gt 1 r with h|h
  · exact Or.inl ((radialFactor_above hγ h).trans (Real.one_le_sqrt.mpr hm))
  have he := radialFactor_times_speed hγ.1.le hr h.le
  rcases le_or_gt 1 (√m*r) with hs|hs
  · have hr' : 0 < r := by
      by_contra! hz
      linarith only [hs,mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg m) hz]
    exact Or.inl ((mul_le_mul_iff_left₀ hr').mp (he.trans hs))
  right
  calc
    _ = √m * (√m*r) * (radialFactor γ r*r) := by
      rw [← mul_assoc (√m) (√m) r,← sq,Real.sq_sqrt hp.le]
      ring
    _ ≤ √m * 1 * 1 := by
      have hn := radialFactor_nonneg γ hr
      gcongr
    _ = _ := by ring

theorem LogSlice.band_square (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (h : SoftPart b γ W K) (hm : 1 ≤ m) (hp : pairSize p ≤ 2*m) :
    |squareGainLog W f p| ≤ 18*L^2*b.betaTwo * (m*√m) := by
  have hb := b.second_pos
  have hn := one_pos.trans_le hm
  have hr := speed_nonneg p
  have hx := pairSize_pos p
  have he := angularEnergy_le h.folded h.dominated p
  rcases radial_alternative hγ hr hm with hu|hu
  · refine (hf.square_energy_bound h.folded h.dominated p).trans ?_
    have hv := he.trans (mul_le_mul_of_nonneg_right hu hb.le)
    have ha := mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*L^2))
      hv (angularEnergy_nonneg W p) (by positivity)
    exact ha.trans (by linarith only [show 0 ≤ L^2*b.betaTwo*m*√m by positivity])
  refine (hf.square_speed_bound h.folded h.dominated p).trans ?_
  have hv := radialFactor_nonneg γ hr
  have hz := angularEnergy_nonneg W p
  calc
    _ ≤ (3*L)^2/2 * (2*m)^2 * speed p^2 * (radialFactor γ (speed p) * b.betaTwo) := by
      gcongr
    _ = 18*L^2*b.betaTwo * (m * (m*speed p^2*radialFactor γ (speed p))) := by ring
    _ ≤ _ := by gcongr

end FengWangKac.Boltzmann
