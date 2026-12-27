import FengWangKac.BoltzmannTiltCollisionGap

/-! # Integrating the collision drift up to the observation time -/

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

def driftError (b : Angular) (L C a R t : ℝ) :=
  (evolutionPrice b L C a R*t + fluxPrice b L C a * farScale a R)*t

theorem driftError_nonneg (b : Angular) (hl : 0 ≤ L) (hc : 0 ≤ C) (ha : 0 < a)
    (R : ℝ) (ht : 0 ≤ t) : 0 ≤ driftError b L C a R t :=
  mul_nonneg (add_nonneg (mul_nonneg (evolutionPrice_nonneg _ hl hc ha _) ht)
    (mul_nonneg (fluxPrice_nonneg _ hl _ ha) (farScale_pos _ _).le)) ht

theorem forward_remainder (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hu : LogSolution b₀ γ u₀ T₀ c C a A L) (ht : t ∈ Icc (0:ℝ) T₀)
    (R : ℝ) (x : Velocity) :
    |u₀ t x - forward (retained b₀ γ) (u₀ 0) t x| ≤
      relativePrice b₀ L C R*t*u₀ 0 x + driftError b₀ L C a R t * weight (a/8) x := by
  have hi : IntervalIntegrable (fun s => softQ b₀ γ (u₀ s) x) volume 0 t := by
    refine (hu.integrable x).mono_set ?_
    rw [uIcc_of_le ht.1,uIcc_of_le hu.time]
    exact Icc_subset_Icc le_rfl ht.2
  let q := Boltzmann.Q (retained b₀ γ) (u₀ 0) (u₀ 0) x
  have hq : t*q = ∫ _ in (0:ℝ)..t, q := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [hu.equation x t ht,forward,add_sub_add_left_eq_sub,hq,
    ← intervalIntegral.integral_sub hi intervalIntegrable_const,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := relativePrice b₀ L C R * u₀ 0 x + (evolutionPrice b₀ L C a R*t +
      fluxPrice b₀ L C a * farScale a R) * weight (a/8) x) ?_).trans_eq ?_
  · intro s hs
    rw [Set.uIoc_of_le ht.1] at hs
    rw [Real.norm_eq_abs]
    exact collision_gap hb hγ hu ⟨hs.1.le,hs.2.trans ht.2⟩ hs.2 R x
  rw [sub_zero,abs_of_nonneg ht.1,driftError]
  ring

theorem forward_reference (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hu : LogSolution b₀ γ u₀ T₀ c C a A L) (ht : t ∈ Icc (0:ℝ) T₀)
    (hl : rateClock b₀*t ≤ 1/2) (R : ℝ)
    (hs : 2*relativePrice b₀ L C R*t ≤ s) (hd : driftError b₀ L C a R t * weightMass (a/8) ≤ d) :
    ReferenceError (forward (retained b₀ γ) (u₀ 0) t) (u₀ t) s d := by
  have hf := hu.initial
  have ha := hf.bounds.decay
  have hj := hf.logControl.nonneg
  have hc := hf.bounds.upper_pos.le
  have hp := relativePrice_nonneg b₀ hj hc R
  have hv := driftError_nonneg b₀ hj hc ha R ht.1
  refine ⟨fun x => driftError b₀ L C a R t * weight (a/8) x,
    (weight_int (by positivity : 0 < a/8)).const_mul _,?_,?_⟩
  · rw [integral_const_mul]
    exact hd
  filter_upwards [forward_lower (retained_clock hb hγ) hf.density (slice_test hf) ht.1 hl]
    with x hx
  refine ⟨mul_nonneg hv (weight_pos _ _).le,?_⟩
  rw [abs_sub_comm]
  refine (forward_remainder hb hγ hu ht R x).trans (add_le_add ?_ le_rfl)
  have he := (hu.slice t ht).density.pos x
  have hi := hf.density.pos x
  have h₀ := mul_nonneg hp ht.1
  have h₁ : 0 ≤ forward (retained b₀ γ) (u₀ 0) t x + u₀ t x := by
    linarith only [hx,he,hi]
  linarith only [mul_le_mul_of_nonneg_right hs h₁,mul_le_mul_of_nonneg_left hx h₀,
    mul_nonneg h₀ he.le]

end Tilt

end Matching

end FengWangKac.Boltzmann
