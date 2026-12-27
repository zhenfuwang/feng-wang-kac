import FengWangKac.BoltzmannTiltRemainder

/-! # A Gaussian time modulus for a log-controlled solution -/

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

def WeightedGap (f g : Velocity → ℝ) (a D : ℝ) : Prop :=
  ∀ x, |f x-g x| ≤ D * weight a x

theorem solution_gap (hb : b₀.Folded) (hγ : VerySoft γ)
    (hu : LogSolution b₀ γ u₀ T₀ c C a A L) (ht : t ∈ Icc (0:ℝ) T₀) :
    WeightedGap (u₀ t) (u₀ 0) (a/8) (fluxPrice b₀ L C a*t) := by
  intro x
  rw [hu.equation x t ht,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := fluxPrice b₀ L C a*weight (a/8) x) ?_).trans ?_
  · intro s hs
    rw [Set.uIoc_of_le ht.1] at hs
    rw [Real.norm_eq_abs]
    exact soft_decay (hu.slice s ⟨hs.1.le,hs.2.trans ht.2⟩) hb hγ x
  rw [sub_zero,abs_of_nonneg ht.1]
  exact le_of_eq (by ring)

theorem weight_product (a : ℝ) (p : Pair) : weight a p.1 * weight a p.2 = pairBell a p := by
  rw [weight,weight,pairBell,energy,mul_add,exp_add]

theorem WeightedGap.pair (h : WeightedGap f g (a/8) D)
    (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A) (p : Pair) :
    |product f f p-product g g p| ≤ 2*C*D*pairBell (a/8) p := by
  have ha := hf.decay
  have hc := hf.upper_pos
  have hj : a/8 ≤ a := by linarith only [ha]
  have h₁ : |f p.2| ≤ C*weight (a/8) p.2 := by
    rw [abs_of_pos (hf.pos _)]
    exact (hf.upper _).trans (mul_le_mul_of_nonneg_left (weight_mono hj _) hc.le)
  have h₂ : |g p.1| ≤ C*weight (a/8) p.1 := by
    rw [abs_of_pos (hg.pos _)]
    exact (hg.upper _).trans (mul_le_mul_of_nonneg_left (weight_mono hj _) hc.le)
  rw [show product f f p-product g g p =
    (f p.1-g p.1)*f p.2+g p.1*(f p.2-g p.2) by unfold product; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,← weight_product]
  refine (add_le_add (mul_le_mul (h _) h₁ (abs_nonneg _) ((abs_nonneg _).trans (h _)))
    (mul_le_mul h₂ (h _) (abs_nonneg _) ((abs_nonneg _).trans h₂))).trans_eq ?_
  ring

end Tilt

end Matching

end FengWangKac.Boltzmann
