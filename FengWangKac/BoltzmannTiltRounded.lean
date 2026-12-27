import FengWangKac.BoltzmannTiltCoreLaw

/-! # Normalizing the mollified pair law and quantifying the pointwise error -/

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

def roundPair (f : Velocity → ℝ) (P : Pair → ℝ) (δ : ℝ) :=
  normalized f (blur P δ)

structure Rounded (f : Velocity → ℝ) (P Q : Pair → ℝ) (K δ : ℝ) : Prop where
  law : Law f Q
  spatial : Spatial Q K
  upper : ∀ p, Q p ≤ 2*exp (K*δ)*P p
  lower : ∀ p, P p ≤ exp (2*K*δ)*Q p

theorem round_mass (hf : PositiveDensity f) (h : Spatial P K) (hd : 0 ≤ δ)
    (hp : ∀ p, 1/2 ≤ P p) (hu : normalizer f P ≤ 1) :
    normalizer f (blur P δ) ∈ Icc (1/2:ℝ) (exp (K*δ)) := by
  refine ⟨normalizer_lower hf (h.blur_test _) (fun _ => blur_lower h.test
    (fun _ _ => hp _)),?_⟩
  have hi := (pairDensity_integrable hf h.test).const_mul (exp (K*δ))
  refine (integral_mono (pairDensity_integrable hf (h.blur_test δ)) hi (fun p => ?_)).trans ?_
  · rw [pairDensity,pairDensity,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.blur_close hd p).2 (product_pos hf _).le
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (exp_pos _).le hu

theorem rounded (hf : PositiveDensity f) (hm : Measurable f) (h : Spatial P K)
    (hd : 0 ≤ δ) (hp : ∀ p, 1/2 ≤ P p) (hu : normalizer f P ≤ 1) :
    Rounded f P (roundPair f P δ) K δ := by
  have hn := round_mass hf h hd hp hu
  have hj := h.blur_spatial δ
  have hv : 0 < normalizer f (blur P δ) := lt_of_lt_of_le (by norm_num) hn.1
  refine ⟨normalized_law hf hm hj hv,normalize_spatial hj (inv_nonneg.mpr hv.le),
    fun p => ?_,fun p => ?_⟩
  · have hh : (normalizer f (blur P δ))⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hv]
      linarith only [hn.1]
    rw [mul_assoc]
    exact mul_le_mul hh (h.blur_close hd p).2 (hj.nonneg _) (by norm_num)
  have hh := (h.blur_close hd p).1
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hh
  have hl : blur P δ p ≤ exp (K*δ)*roundPair f P δ p := by
    have h₀ : 1 ≤ exp (K*δ)*(normalizer f (blur P δ))⁻¹ := by
      rw [← div_eq_mul_inv,one_le_div hv]
      exact hn.2
    rw [roundPair,normalized,← mul_assoc]
    exact le_mul_of_one_le_left (hj.nonneg _) h₀
  refine hh.trans ((mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← exp_add,show K*δ+K*δ=2*K*δ by ring]

theorem rounded_core (hw : Clock W L) (hf : PositiveDensity f) (ht : Test f)
    (h : Spatial (core (updated W L f) B R) K) (hb : 1 ≤ B) (hd : 0 ≤ δ) :
    Rounded f (core (updated W L f) B R) (roundPair f (core (updated W L f) B R) δ) K δ := by
  refine rounded hf ht.meas h hd (core_floor _ _ _) ?_
  obtain ⟨hi,hu⟩ := update_mass hw hf ht
  exact (integral_mono (pairDensity_integrable hf h.test) hi (fun p =>
    mul_le_mul_of_nonneg_right (core_le hb (updated_lower hw hf p) R)
      (product_pos hf _).le)).trans_eq hu

end Tilt

end Matching

end FengWangKac.Boltzmann
