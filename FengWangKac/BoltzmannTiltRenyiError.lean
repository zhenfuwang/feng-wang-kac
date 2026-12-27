import FengWangKac.BoltzmannTiltRenyiMoment

/-! # The integrated Rényi cost of relative and absolute comparison errors -/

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

def ReferenceError (f g : Velocity → ℝ) (s d : ℝ) : Prop :=
  ∃ E : Velocity → ℝ, Integrable E ∧ (∫ x, E x) ≤ d ∧
    ∀ᵐ x ∂volume, 0 ≤ E x ∧ |f x - g x| ≤ s*(f x + g x) + E x

theorem ReferenceError.symm (h : ReferenceError f g s d) : ReferenceError g f s d := by
  obtain ⟨E,hi,hb,he⟩ := h
  refine ⟨E,hi,hb,he.mono fun x hx => ⟨hx.1,?_⟩⟩
  rw [abs_sub_comm,add_comm (g x)]
  exact hx.2

theorem ReferenceError.integrated (h : ReferenceError f g s d)
    (hf : PositiveDensity f) (hg : PositiveDensity g) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hB : 0 < B) (hK : 1 ≤ K) (hk : B ≤ K^64)
    (hi : Integrable (renyiIntegrand r f g)) (hj : Integrable (renyiIntegrand (65*r) f g)) :
    renyiMoment r f g - 1 ≤ 12*K*(s^2+d) + B⁻¹ * renyiMoment (65*r) f g := by
  obtain ⟨E,hE,hd,he⟩ := h
  have h₁ := hf.integrable
  have h₂ := hg.integrable
  have h₃ := (h₁.sub' h₂).const_mul r
  have h₄ := (h₁.add'' h₂).const_mul (s^2)
  have h₅ := hE.const_mul 2
  have hu := integral_mono_ae ((hi.sub' h₁).sub' h₃)
    (((h₄.add'' h₅).const_mul (6*K)).add'' (hj.const_mul B⁻¹))
    (he.mono fun x hx => renyi_gap (hf.pos x) (hg.pos x) hr hr' hB hK hk hx.1 hx.2)
  rw [integral_sub (hi.sub' h₁) h₃,integral_sub hi h₁,integral_const_mul,
    integral_sub h₁ h₂,integral_add ((h₄.add'' h₅).const_mul _) (hj.const_mul _),
    integral_const_mul,integral_add h₄ h₅,integral_const_mul,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,hf.mass,hg.mass] at hu
  unfold renyiMoment
  linarith only [hu,mul_le_mul_of_nonneg_left hd (zero_le_one.trans hK)]

theorem GaussianComparison.divergence (h : GaussianComparison f g c C a A)
    (he : ReferenceError f g s d) (hB : 0 < B) (hK : 1 ≤ K) (hk : B ≤ K^64) :
    let r := order a A
    Integrable (renyiIntegrand r f g) ∧
      renyiDivergence r f g ≤
        (12*K*(s^2+d) + B⁻¹ * comparisonMoment c C a (65*r)) / r := by
  intro r
  have hr : 0 < r := order_pos h.decay h.exponent
  have hs : 65*r*A ≤ a/2 := order_small a h.exponent
  obtain ⟨hj,hb⟩ := h.moment (by positivity : (0:ℝ) ≤ 65*r) hs
  have hi := (h.moment hr.le (by linarith only [hs,mul_pos hr h.exponent])).1
  have ht := he.integrated h.source h.target hr.le (order_le _ _) hB hK hk hi hj
  have hp := zero_lt_one.trans_le (renyiMoment_one_le hr h.source h.target hi)
  exact ⟨hi,div_le_div_of_nonneg_right ((log_le_sub_one_of_pos hp).trans (ht.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))))) hr.le⟩

end Tilt

end Matching

end FengWangKac.Boltzmann
