import FengWangKac.BoltzmannTiltSubpower

/-! # Growth of the projection, the energy tail and the finite matching cost -/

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

theorem logRadius_top (ha : 0 < a) : Tendsto (logRadius a) atTop atTop := by
  have h : Tendsto (fun n : ℕ => 1+log (n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  change Tendsto (fun n => logRadius a n) atTop atTop
  simp only [logRadius,Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (h.const_mul_atTop (by positivity : 0 < 1+4/a))

theorem level_radius (hn : 1 ≤ n) (ha : 0 < a) (ha' : a ≤ 1) :
    Dimer.level n ≤ logRadius a n ^ 2 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1)
    (show (0:ℝ) ≤ n by positivity)
  have he := log_le_log (by positivity : 0 < (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ exp 1*n by linarith)
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp] at he
  have hv : 1 ≤ 4/a := (le_div_iff₀ ha).mpr (by linarith)
  rw [Dimer.level,logRadius_sq ha hn]
  linarith only [he,mul_le_mul_of_nonneg_right hv (zero_le_one.trans (logFactor_one hn)),
    log_nonneg hp]

theorem radius_six (ha : 0 < a) (hn : 1 ≤ n) :
    logRadius a n ^ 6 = (1+4/a)^3 * (1+log (n:ℝ))^3 := by
  rw [show 6 = 2*3 by rfl,pow_mul,logRadius_sq ha hn,mul_pow]

theorem projection_subpower (b : Angular) (hl : 0 ≤ L) (hC : 0 ≤ C) (ha : 0 < a) :
    Subpower (fun n => projectionCost b L C (2+logRadius a n^2)) := by
  have hx : Subpower (fun n => exp (2*L * √(2+logRadius a n ^ 2))) := by
    refine (Subpower.radius_exp ha (4*L)).mono ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hr := logRadius_one ha hn
    have he : √(2+logRadius a n ^ 2) ≤ 2*logRadius a n := by
      apply (Real.sqrt_le_iff).mpr
      constructor <;> nlinarith
    exact ⟨(exp_pos _).le,exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left he hl])⟩
  have hm := (Subpower.constant (by positivity : 0 ≤ 3*L)).add
    ((Subpower.constant (by positivity : 0 ≤ 4*L^2)).mul hx)
  have hy := (Subpower.constant two_pos.le).add ((Subpower.radius ha).pow 2)
  exact (((hm.mul hy).mul (Subpower.constant b.second_pos.le)).mul
    (Subpower.constant (radialEnvelope_pos hC).le)).add (Subpower.constant zero_le_one)

theorem radius_tail (ha : 0 < a) (ha' : a ≤ A/2) (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, tailBudget (logRadius a n) C A ≤ scalePow n (-796) := by
  filter_upwards [eventually_large,power_constant (linearMoment_nonneg hC A)] with n hn he
  have hl : exp (-(A/2*(logRadius a n^2/2)/2)) ≤ (n:ℝ)⁻¹ := by
    refine le_trans ?_ (logRadius_tail ha hn.one)
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg (logRadius a n))])
  exact (mul_le_mul_of_nonneg_right hl he.nonneg).trans
    (((hn.reciprocal.mul he).mono hn (by norm_num : (-960:ℝ)+1 ≤ -796)).le)

end Tilt

end Matching

end FengWangKac.Boltzmann
