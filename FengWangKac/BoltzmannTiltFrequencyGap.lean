import FengWangKac.BoltzmannTiltLostAngle

/-! # A uniform frequency error for the retained cutoff -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

theorem rate_gap (b : Angular) (hγ : VerySoft γ) (he : 0 < ε) (p : Pair) (σ : Direction) :
    retained b γ (p,σ) - clipped b γ ε (p,σ) ≤
      16*ε*powerWeight b 2 (dot (incoming p) σ) + 4*lostWeight b ε (dot (incoming p) σ) := by
  have hu := (clipped b γ ε).nonneg (p,σ)
  have hv := powerWeight_nonneg b 2 (dot (incoming p) σ)
  have hw := lostWeight_nonneg b ε (dot (incoming p) σ)
  have hl : 0 ≤ 16*ε*powerWeight b 2 (dot (incoming p) σ) := by positivity
  have hr : 0 ≤ 4*lostWeight b ε (dot (incoming p) σ) := by positivity
  by_cases hs : ε ≤ Boltzmann.speed p
  · by_cases ha : dot (incoming p) σ ≤ cos ε
    · rw [clipped_eq b γ ε (p,σ) ha hs,sub_self]
      exact add_nonneg hl hr
    refine (sub_le_self _ hu).trans ((retained_bound b hγ p σ).trans ?_)
    have hh : lostWeight b ε (dot (incoming p) σ) =
        powerWeight b 2 (dot (incoming p) σ) := by
      rw [lostWeight,truncatedAngle,if_neg ha,sub_zero,powerWeight,rpow_two]
    rw [hh]
    exact le_add_of_nonneg_left hl
  refine (sub_le_self _ hu).trans (le_add_of_le_of_nonneg ?_ hr)
  rw [retained_eq,powerWeight,rpow_two]
  have hj := profile_linear_le γ (speed_nonneg p) (arccos_nonneg (cosine p σ)) (arccos_le_pi _)
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (not_le.mp hs).le
    (by norm_num : (0:ℝ) ≤ 16)) (sq_nonneg (arccos (cosine p σ)))
  refine (mul_le_mul_of_nonneg_right (hj.trans hi) (b.nonneg _)).trans ?_
  unfold cosine dot
  exact le_of_eq (by ring)

theorem frequency_gap (hb : PowerAngles b₀ β ν₀ θ c C) (hγ : VerySoft γ)
    (he : 0 < ε) (p : Pair) :
    (retained b₀ γ).pair.frequency p - (clipped b₀ γ ε).pair.frequency p ≤
      lostFrequency b₀ ε := by
  have hi : Integrable (fun σ => retained b₀ γ (p,σ)) surface := (retained_clock hb hγ).bounded.integrable p
  have hj : Integrable (fun σ => clipped b₀ γ ε (p,σ)) surface := (clipped_clock hb hγ ε).bounded.integrable p
  have hu := (hb.power_integrable hb.exponent.2 (incoming p)).const_mul (16*ε)
  have hv := (lost_integrable hb ε (incoming p)).const_mul 4
  change (∫ σ, retained b₀ γ (p,σ) ∂surface) - (∫ σ, clipped b₀ γ ε (p,σ) ∂surface) ≤ _
  rw [← integral_sub hi hj]
  refine (integral_mono (hi.sub' hj) (hu.add'' hv) (rate_gap _ hγ he p)).trans_eq ?_
  rw [integral_add hu hv,integral_const_mul,integral_const_mul,angleMoment_eq,lost_eq]
  rfl

end Tilt

end Matching

end FengWangKac.Boltzmann
