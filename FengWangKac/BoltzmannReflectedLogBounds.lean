import FengWangKac.BoltzmannLogIncrement
import FengWangKac.SharpCommonScore

/-! # Quadratic logarithmic flux and the one-sided reflected gain -/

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

theorem reflectedLog_le (hf : PositiveDensity f) (p : Pair) (σ : Direction) :
    reflectedLog f p σ ≤ reflectedGain f p σ :=
  add_le_add (Real.log_le_sub_one_of_pos (gainRatio_pos hf _))
    (Real.log_le_sub_one_of_pos (gainRatio_pos hf _))

theorem ratio_error (hf : PositiveDensity f) (p : Pair) (σ : Direction)
    (hD : |logIncrement f p σ| ≤ D) :
    gainRatio f (p,σ) - 1 - logIncrement f p σ ≤ logIncrement f p σ ^ 2 * exp D := by
  have hu := Common.exp_error (logIncrement f p σ)
  rw [show exp (logIncrement f p σ) = gainRatio f (p,σ) from
    Real.exp_log (gainRatio_pos hf _)] at hu
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD) (sq_nonneg (logIncrement f p σ))
  linarith only [hu,he]

def gainGrowth (L D : ℝ) := 3*L + 4*L^2 * exp D

theorem gainGrowth_nonneg (hL : 0 ≤ L) (D : ℝ) : 0 ≤ gainGrowth L D := by
  unfold gainGrowth
  positivity

namespace LogSlice

theorem square_energy (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    logIncrement f p σ ^ 2 ≤ 2*L^2*pairSize p*speed p^2*(1-dot (incoming p) σ) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h.log_shift p σ) 2
  simp only [sq_abs,mul_pow,shift_square,Real.sq_sqrt (pairSize_pos p).le] at hh
  exact hh.trans_eq (by ring)

theorem square_speed (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    logIncrement f p σ ^ 2 ≤
      (3*L)^2/2*pairSize p^2*speed p^4*(1-dot (incoming p) σ) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h.log_speed p σ) 2
  simp only [sq_abs,mul_pow,shift_square] at hh
  exact hh.trans_eq (by ring)

theorem gain_lower (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    -(3*L*pairSize p*speed p^2*(1-dot (incoming p) σ)) ≤ reflectedGain f p σ :=
  (abs_le.mp (h.log_mirror p σ)).1.trans (reflectedLog_le h.density p σ)

theorem gain_mirror (h : LogSlice f c C a A L) (p : Pair) (σ : Direction)
    (hD : 2*L*√(pairSize p)*‖shift p σ‖ ≤ D) :
    |reflectedGain f p σ| ≤ gainGrowth L D * pairSize p * speed p^2 * (1-dot (incoming p) σ) := by
  have he (τ : Direction) (ht : dot (incoming p) τ = dot (incoming p) σ) :
      gainRatio f (p,τ) - 1 - logIncrement f p τ ≤
        2*L^2*pairSize p*speed p^2*(1-dot (incoming p) σ)*exp D := by
    have hz : ‖shift p τ‖ = ‖shift p σ‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [shift_square,shift_square,ht]
    have hd := h.log_shift p τ
    rw [hz] at hd
    have hx := h.square_energy p τ
    rw [ht] at hx
    exact (ratio_error h.density p τ (hd.trans hD)).trans
      (mul_le_mul_of_nonneg_right hx (exp_pos _).le)
  apply abs_le.mpr
  constructor
  · refine le_trans (neg_le_neg ?_) (h.gain_lower p σ)
    have hp := pairSize_pos p
    have hd := sub_nonneg.mpr (dot_le (incoming p) σ)
    unfold gainGrowth
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hl := (abs_le.mp (h.log_mirror p σ)).2
  unfold reflectedLog at hl
  unfold reflectedGain gainGrowth
  linarith only [hl,he σ rfl,he _ (dot_mirror _ _)]

end LogSlice

end FengWangKac.Boltzmann
