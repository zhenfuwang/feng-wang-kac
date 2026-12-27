import FengWangKac.BoltzmannTiltIntegration

/-! # Integrated entropy cost of the time dependent matching comparison -/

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

theorem Approx.comparison (h : Approx W L f Q (tailError R B ε) K)
    (hz : Combination W₀ W W' 1 1) (hn : 2 ≤ n)
    (h₀ : W₀.pair.Bounded M₀) (hu : W'.pair.Bounded D)
    (hS : Sector S R₀) (hx : SectorLaw S x₀) (hw : Window n L t) (ht : t ≤ 1)
    (hc : 0 ≤ C) (hm : SmallMotion Q C) (hγ : VerySoft γ) (hb : b₀.Folded)
    (hw₀ : ∀ z, W₀ z ≤ full b₀ γ z) (hs : SmallChanges W')
    (hf : LogSlice f c C₀ a A L₀)
    (hh : 2*normalizedEntropy x₀ (tensorDensity f) +
      4*(36*L₀^2*b₀.betaTwo)*(momentAverage γ x₀ + 2*normalizedEntropy x₀ (tensorDensity f))*
        exp (shortExponent L₀ b₀.betaTwo)*t ≤ d₀)
    (hτ : speed n L*t ≤ d₀) (hp : 0 < s) (hB : 0 ≤ B)
    (hd : 1 ≤ n*d) (hd' : d₀ ≤ d) (he : ε ≤ d) (hr : tailBudget R C₀ a ≤ d)
    (hg : ∀ y : State n, SectorLaw S y → normalizedEntropy y (tensorDensity f) ≤ d₀ →
      (n:ℝ)⁻¹ * flux W' y f ≤ M) :
    let Y := (particleForm hn h₀).flow t x₀
    let Z := Tilt.density f Q (speed n L*t)
    Integrable (entropyDensity Y Z) ∧
      normalizedEntropy Y Z ≤ normalizedEntropy x₀ (tensorDensity f) +
        (M + actionBudget L B a K d s C d₀ b₀)*t + d₀/s := by
  obtain ⟨hi,hj,ha⟩ := h.comparison_balance hS hx hf hn h₀ hw
  obtain ⟨he₁,he₂⟩ := short_budgets hS hx hn h₀ hγ hb hw₀ hf ⟨hw.time,ht⟩ hh
  refine ⟨hi,integrated_price hw.time hp hj (hx.thermal_balance hS hn h₀ hw.time).1 ha he₂ ?_⟩
  intro r hv
  have hy := hx.flow hS hn h₀ hv.1
  have hτ' := (mul_le_mul_of_nonneg_left hv.2 hw.forward).trans hτ
  have hle (z) : W' z ≤ full b₀ γ z := by
    refine le_trans ?_ (hw₀ z)
    rw [hz z,one_mul,one_mul]
    exact le_add_of_nonneg_left (W.nonneg z)
  have h₁ := sector_terms hS hy h.clock.bounded hf (label₀ hn)
  have h₂ := sector_terms hS hy hu hf (label₀ hn)
  have hf' := hy.entropy hS hf.density hf.bounds
  have hh' := he₁ r hv
  refine (h.instantaneous_le hz hn h₀ hu hS hy (hw.mem hv) hc hm hγ hb hle hs hf.bounds
    hf' h₁ h₂ (unnormalize hn hh') hτ' hp hB hd hd' he hr).trans ?_
  exact add_le_add (add_le_add (hg _ hy hh') le_rfl) le_rfl

end Tilt

end Matching

end FengWangKac.Boltzmann
