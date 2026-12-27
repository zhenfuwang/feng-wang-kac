import FengWangKac.BoltzmannTiltRounded
import FengWangKac.BoltzmannTiltCriterion

/-! # Spatial, cap and clock estimates for a normalized trial -/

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

def entropyCap (B R : ℝ) := log (1+4*exp 1) + 3*B*R^2

theorem entropyCap_nonneg (hb : 1 ≤ B) (R : ℝ) : 0 ≤ entropyCap B R := by
  have h₀ := zero_le_one.trans hb
  exact add_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)

theorem Rounded.controlled (h : Rounded f (core P B R) Q (K*R) δ)
    (hb : 1 ≤ B) (hr : 1 ≤ R) (hk : 0 < K) (hd : K*R*δ ≤ 1)
    (hu : ∀ p, P p ≤ exp (B * pairSize p)) :
    Controlled Q R K (exp 1) := by
  refine ⟨hr,hk,fun v x hx => ?_,fun v x y _ _ => ?_⟩
  · have hp : 2*R^2 ≤ energy (v,x) := by
      simp only [energy]
      have h₀ := zero_le_one.trans hr
      linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*R) hx.le 2,sq_nonneg R,sq_nonneg ‖v‖]
    refine (h.upper (v,x)).trans ?_
    rw [core_outside hb hr (hu _) hp]
    linarith only [exp_le_exp.mpr hd]
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_right (norm_nonneg _)] using h.spatial.compare (v,x) (v,y)

theorem Rounded.approximate (hw : Clock W L) (ht : Test f)
    (h : Rounded f (core (updated W L f) B R) Q K δ)
    (hb : 1 ≤ B) (hr : 1 ≤ R) (hd : K*δ ≤ 1)
    (hu : ∀ p, updated W L f p ≤ exp (B * pairSize p)) :
    Approx W L f Q (tailError R (4*B) (2*K*δ)) (entropyCap B R) := by
  have hi (p : Pair) : 0 < Q p :=
    pos_of_mul_pos_right ((core_pos _ _ _ _).trans_le (h.lower p)) (exp_pos _).le
  have h₀ := zero_le_one.trans hb
  have hp := updated_lower hw h.law.density
  refine ⟨h.law,hw,ht,hi,entropyCap_nonneg hb R,fun p => ?_,tailError_invariant _ _ _,fun p => ?_⟩
  · have hh := (h.upper p).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hd) (by norm_num))
      (core_bound hb hr (hp p) (hu p)) (core_pos _ _ _ _).le (by positivity))
    rw [entropyCap,exp_add,exp_log (by positivity)]
    linarith only [hh,one_le_exp_iff.mpr (by positivity : 0 ≤ 3*B*R^2)]
  have hj := log_le_log (core_pos _ _ _ _) (h.lower p)
  rw [log_mul (exp_pos _).ne' (hi p).ne',log_exp] at hj
  have hh := core_log hb (lt_of_lt_of_le (by norm_num) (hp p)) R
  unfold tailError
  linarith only [hj,hh]

end Tilt

end Matching

end FengWangKac.Boltzmann
