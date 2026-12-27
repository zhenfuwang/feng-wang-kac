import FengWangKac.BoltzmannTiltCarre
import FengWangKac.BoltzmannTiltBounded

/-! # The log matching correction has energy proportional to the occupied fraction -/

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

def variationRate (K C : ℝ) (b : Angular) := 2 * logCost K C ^ 2 * b.betaTwo

theorem variationRate_nonneg (K C : ℝ) (b : Angular) : 0 ≤ variationRate K C b :=
  mul_nonneg (by positivity) b.second_pos.le

namespace Approx
variable (h : Approx W L f Q T K)
include h

theorem carre_mean (hn : 2 ≤ n) (hτ : τ ∈ Icc (0:ℝ) (1/2))
    (hc : 0 ≤ C) (hm : SmallMotion Q C)
    (hγ : VerySoft γ) (hb : b₀.Folded) (hw : ∀ z, W' z ≤ full b₀ γ z)
    (hs : SmallChanges W') (X : Configuration n) :
    carreMean W' (correction Q τ) X ≤
      variationRate K C b₀ * (n:ℝ)⁻¹ * count Q τ X := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n:ℝ)-1 ≠ 0 := by linarith
  have he := pairs_mono (A := fun i j => carreStep W' i j (correction Q τ) X)
    (B := fun i j => variationRate K C b₀ * (chance Q τ X i + chance Q τ X j))
    (fun _ _ hij => h.step_carre hτ hij.ne h.cost h.cap hc hm hγ hb hw hs X)
  rw [← pairs_mul,pair_projection] at he
  refine (mul_le_mul_of_nonneg_left he (normalization_pos hn).le).trans_eq ?_
  rw [normalization,count]
  field_simp

theorem correction_estimate (hn : 2 ≤ n) (hτ : τ ∈ Icc (0:ℝ) (1/2))
    (hc : 0 ≤ C) (hm : SmallMotion Q C)
    (hγ : VerySoft γ) (hb : b₀.Folded) (hw : ∀ z, W' z ≤ full b₀ γ z)
    (hs : SmallChanges W') (hu : W'.pair.Bounded D)
    (hF : EntropyPair F (tensorDensity f)) :
    expectation F (carreMean W' (correction Q τ)) ≤
      variationRate K C b₀ * (n:ℝ)⁻¹ * expectation F (count Q τ) := by
  have ht := h.correction_test n hτ.1
  obtain ⟨B,hB⟩ := ht.bound
  have hi := (carre_pairing hu hF.integrable_left ht.meas.aestronglyMeasurable
    (B := B) (fun V => (Real.norm_eq_abs _).trans_le (hB V))).1
  have hj := weighted_test hF.integrable_left (h.count_test hτ.1 n)
  rw [expectation,expectation,← integral_const_mul]
  refine integral_mono_ae hi (hj.const_mul _) ?_
  filter_upwards [hF.nonneg] with X hx
  rw [mul_left_comm (_ * _ : ℝ) (F X)]
  exact mul_le_mul_of_nonneg_left (h.carre_mean hn hτ hc hm hγ hb hw hs X) hx

theorem correction_small (hn : 2 ≤ n) (hτ : τ ∈ Icc (0:ℝ) (1/2))
    (hc : 0 ≤ C) (hm : SmallMotion Q C) (hγ : VerySoft γ) (hb : b₀.Folded)
    (hw : ∀ z, W' z ≤ full b₀ γ z) (hs : SmallChanges W') (hu : W'.pair.Bounded D)
    (hF : EntropyPair F (tensorDensity f)) (hh : (∫ X, entropyDensity F (tensorDensity f) X) ≤ n*d)
    (ht : τ ≤ d) :
    expectation F (carreMean W' (correction Q τ)) ≤
      variationRate K C b₀ * (1+2*exp 2) * d := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : expectation F (count Q τ) ≤ n * ((1+2*exp 2)*d) := by
    refine (h.expected_count hF hτ).trans ?_
    linarith only [hh,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*exp 2*n)]
  refine (h.correction_estimate hn hτ hc hm hγ hb hw hs hu hF).trans
    ((mul_le_mul_of_nonneg_left he (mul_nonneg (variationRate_nonneg _ _ _) (by positivity))).trans_eq ?_)
  rw [mul_assoc,inv_mul_cancel_left₀ hn',mul_assoc]

end Approx

end Tilt

end Matching

end FengWangKac.Boltzmann
