import FengWangKac.BoltzmannTiltCoreVariation

/-! # Global spatial comparison for the capped pair function -/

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

structure Spatial (P : Pair → ℝ) (K : ℝ) : Prop where
  slope : 0 ≤ K
  test : Test P
  nonneg : ∀ p, 0 ≤ P p
  symm : ∀ p, P p.swap = P p
  compare : ∀ p q, P p ≤ exp (K*‖p-q‖) * P q

theorem spatial_of_rows (hk : 0 ≤ K) (ht : Test P) (hp : ∀ p, 0 ≤ P p)
    (hs : ∀ p, P p.swap = P p)
    (hc : ∀ x y z : Velocity, P (x,y) ≤ exp (K*‖y-z‖) * P (x,z)) :
    Spatial P (2*K) := by
  refine ⟨by positivity,ht,hp,hs,?_⟩
  rintro ⟨x,y⟩ ⟨v,w⟩
  have hh : P (x,w) ≤ exp (K*‖x-v‖) * P (v,w) := by
    rw [← hs (x,w),← hs (v,w)]
    exact hc w x v
  refine (hc x y w).trans ((mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_)
  rw [← mul_assoc,← exp_add,Prod.norm_def]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hp _)
  simp only [Prod.fst_sub,Prod.snd_sub]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left ‖x-v‖ ‖y-w‖) hk,
    mul_le_mul_of_nonneg_left (le_max_right ‖x-v‖ ‖y-w‖) hk]

def coreConstant (c C A L : ℝ) := 2*coreSlope (updateLog c C A) (updateFactor L)

theorem coreConstant_pos (c C : ℝ) (ha : 0 < A) (hl : 0 ≤ L) : 0 < coreConstant c C A L :=
  mul_pos (by norm_num) (coreSlope_pos (updateLog_one _ _ ha) (updateFactor_pos hl).le)

theorem spatial_core (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (hr : 1 ≤ R) :
    Spatial (core (updated (retained b₀ γ) (rateClock b₀) f) (updateLog c C A) R)
      (coreConstant c C A L*R) := by
  have hw := retained_clock hb hγ
  have hl := updateFactor_pos hf.logControl.nonneg
  have ht := slice_test hf
  have hu := update_upper hw hf
  have hp := updated_lower hw hf.density
  have hk := updateLog_one c C hf.bounds.exponent
  have hs := coreSlope_pos hk hl.le
  rw [coreConstant,mul_assoc]
  refine spatial_of_rows (mul_nonneg hs.le (zero_le_one.trans hr))
    (core_test hk hr (updated_meas _ _ ht) hp hu) (fun _ => (core_pos _ _ _ _).le)
    (core_symm (update_symm hw hf.density ht) _ _) ?_
  exact core_variation hk hl.le hr hp hu
    (fun _ _ _ h h' => update_variation hb hγ hf ht (by linarith only [hr]) h h')

end Tilt

end Matching

end FengWangKac.Boltzmann
