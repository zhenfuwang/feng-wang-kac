import FengWangKac.BoltzmannTiltForwardTransfer

/-! # A pointwise Gaussian bound for the full collision term and its high-energy region -/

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

def weight (a : ℝ) (v : Velocity) := exp (-a * ‖v‖^2)

def farScale (a R : ℝ) := exp (-(a/8)*R^2)

def fluxPrice (b : Angular) (L C a : ℝ) :=
  collisionScale L C a * b.betaTwo * fluxEnvelopeMass (a/4)

theorem weight_pos (a : ℝ) (x : Velocity) : 0 < weight a x := exp_pos _

theorem weight_int (ha : 0 < a) : Integrable (weight a) := gaussian_integrable_velocity ha

theorem weight_mono (ha : a ≤ A) (x : Velocity) : weight A x ≤ weight a x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg _))

theorem farScale_pos (a R : ℝ) : 0 < farScale a R := exp_pos _

theorem fluxPrice_nonneg (b : Angular) (hl : 0 ≤ L) (C : ℝ) (ha : 0 < a) :
    0 ≤ fluxPrice b L C a :=
  mul_nonneg (mul_nonneg (collisionScale_nonneg hl ha _) b.second_pos.le)
    (fluxEnvelopeMass_nonneg (by positivity))

theorem split_weight (ha : 0 < a) (he : R^2 ≤ energy (x,y)) :
    pairBell (a/2) (x,y) ≤ farScale a R * weight (a/8) x * pairBell (a/4) (x,y) := by
  unfold pairBell farScale weight
  rw [← exp_add,← exp_add,exp_le_exp]
  have hx : ‖x‖^2 ≤ energy (x,y) := le_add_of_nonneg_right (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left he ha.le,mul_le_mul_of_nonneg_left hx ha.le]

def fluxWeight (b : Angular) (L C a R : ℝ) (v : Velocity) :=
  collisionScale L C a * b.betaTwo * (farScale a R * weight (a/8) v)

theorem fluxWeight_nonneg (b : Angular) (hl : 0 ≤ L) (C : ℝ) (ha : 0 < a)
    (R : ℝ) (x : Velocity) : 0 ≤ fluxWeight b L C a R x :=
  mul_nonneg (mul_nonneg (collisionScale_nonneg hl ha _) b.second_pos.le)
    (mul_nonneg (farScale_pos _ _).le (weight_pos _ _).le)

theorem flux_weighted (hf : LogSlice f c C a A L) (hb : b₀.Folded)
    (hw : ∀ z, W z ≤ full b₀ γ z) (he : R^2 ≤ energy (x,y)) :
    |densityExcess W f (x,y)| ≤ fluxWeight b₀ L C a R x * weightedRadial (a/4) γ x y := by
  have ha := hf.bounds.decay
  have hh := mul_le_mul_of_nonneg_right (split_weight ha he)
    (mul_nonneg (mul_nonneg (collisionScale_nonneg hf.logControl.nonneg ha C) b₀.second_pos.le)
      (radialFactor_nonneg γ (speed_nonneg (x,y))))
  refine (hf.density_abs hb hw (x,y)).trans ?_
  unfold fluxWeight weightedRadial
  change _ ≤ _ * (pairBell _ _ * radialFactor γ (Boltzmann.speed (x,y)))
  linarith only [hh]

theorem soft_decay (hf : LogSlice f c C a A L) (hb : b₀.Folded) (hγ : VerySoft γ)
    (x : Velocity) : |softQ b₀ γ f x| ≤ fluxPrice b₀ L C a * weight (a/8) x := by
  have ha := hf.bounds.decay
  have ht := (weightedRadial_mean (by positivity : 0 < a/4) hγ x).scale
    (fluxWeight_nonneg b₀ hf.logControl.nonneg C ha 0 x)
  rw [softQ,← densityProjection_eq,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ht.integrable ?_).trans (ht.le.trans_eq ?_)
  · filter_upwards with y
    rw [Real.norm_eq_abs]
    exact flux_weighted hf hb (fun _ => le_rfl) (by simpa using energy_nonneg (x,y))
  simp only [fluxWeight,fluxPrice,farScale,sq,mul_zero,exp_zero,one_mul]
  ring

end Tilt

end Matching

end FengWangKac.Boltzmann
