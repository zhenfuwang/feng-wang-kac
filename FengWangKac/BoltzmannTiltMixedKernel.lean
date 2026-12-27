import FengWangKac.BoltzmannTiltTranslateKernel

/-! # Uniform control on the union of the two kernel supports -/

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

theorem offset_support (hd : δ ∈ Ioc (0:ℝ) 1) (q v : Pair) (hv : ‖v‖ ≤ 2)
    (hne : kernelPair (q+offsetVector δ v)-kernelPair q ≠ 0) : ‖δ • q‖ ≤ 3 := by
  have hi (p : Pair) (hp : kernelPair p ≠ 0) : ‖δ • p‖ ≤ 1 := by
    have hh := Metric.mem_closedBall.mp (kernel_support hp)
    rw [dist_zero_right] at hh
    rw [norm_smul,Real.norm_of_nonneg hd.1.le]
    exact (mul_le_of_le_one_right hd.1.le hh).trans hd.2
  by_cases h : kernelPair q = 0
  · have hh := hi (q+offsetVector δ v) (fun he => hne (by rw [he,h,sub_zero]))
    rw [smul_add,offset_cancel hd.1,← sub_eq_add_neg] at hh
    exact (norm_le_norm_sub_add (δ • q) v).trans (by linarith only [hh,hv])
  exact (hi q h).trans (by norm_num)

theorem mixed_kernel_bound (h : Spatial P K) (hc : TestBound kernelPair C)
    (hd : δ ∈ Ioc (0:ℝ) 1) (p u v q : Pair) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
    let w := offsetVector δ v
    ‖(kernelPair (q+w)-kernelPair q) * (P (p+δ • q+u)-P (p+δ • q))‖ ≤
      C*‖w‖*(unitCap (q+w)+unitCap q)*(firstFactor K*‖u‖*(exp (3*K)*P p)) := by
  intro w
  have hk := h.slope
  have hp := h.nonneg p
  have hf := firstFactor_nonneg hk
  have hj := kernel_change hc q w
  have hl := (abs_nonneg _).trans hj
  by_cases he : kernelPair (q+w)-kernelPair q = 0
  · rw [he,zero_mul,norm_zero]
    exact mul_nonneg hl (by positivity)
  have hs := offset_support hd q v hv he
  have hi := (h.translate p (δ • q)).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hs hk] : K*‖δ • q‖ ≤ 3*K)) hp)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul hj ((h.first_difference _ _ hu).trans (mul_le_mul_of_nonneg_left hi
    (by positivity))) (abs_nonneg _) hl

def mixedFactor (K C : ℝ) := 2*capMass*C*firstFactor K*exp (4*K)

theorem mixedFactor_nonneg (hk : 0 ≤ K) (hc : 0 ≤ C) : 0 ≤ mixedFactor K C := by
  have hp := capMass_nonneg
  have hi := firstFactor_nonneg hk
  unfold mixedFactor
  positivity

end Tilt

end Matching

end FengWangKac.Boltzmann
