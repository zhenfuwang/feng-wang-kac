import FengWangKac.BoltzmannTiltBalance
import FengWangKac.BoltzmannShortGronwall

/-! # Uniform budgets and integration of the instantaneous error without separating its terms -/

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

theorem sector_terms (hs : Sector S R) (hx : SectorLaw S x₀)
    (hu : W.pair.Bounded D) (hf : LogSlice f c C a A L₀) (k : Fin n) :
    FiniteProduction W x₀ f k := by
  obtain ⟨_,_,hd⟩ := hx.band
  exact hs.finite_production hu hf.density (fun v hv => log_bound (hf.bounds.floor_pos R)
    ⟨hf.bounds.local_floor hv,hf.bounds.upper_const v⟩) hd k

theorem unnormalize (hn : 2 ≤ n) (hh : normalizedEntropy F G ≤ d₀) :
    (∫ X, entropyDensity F G X) ≤ n*d₀ := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (inv_mul_le_iff₀ hpos).mp hh

theorem integrated_price {J D : ℝ → ℝ} {u v : ℝ}
    (ht : 0 ≤ t) (hp : 0 < s)
    (hj : IntervalIntegrable J volume 0 t) (hd : IntervalIntegrable D volume 0 t)
    (he : (∫ r in (0:ℝ)..t, J r) = u-v)
    (hl : (∫ r in (0:ℝ)..t, D r) ≤ d₀)
    (hu : ∀ r ∈ Icc (0:ℝ) t, J r ≤ M + D r / s + B) :
    u ≤ v + (M+B)*t + d₀/s := by
  have hi : IntervalIntegrable (fun _ => M+B) volume 0 t := intervalIntegrable_const
  have hx := hd.const_mul s⁻¹
  have h₁ := intervalIntegral.integral_mono_on ht hj (hi.add hx) (fun r hr => by
    change J r ≤ M+B+s⁻¹*D r
    rw [← div_eq_inv_mul]
    linarith only [hu r hr])
  rw [he,intervalIntegral.integral_add hi hx,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,← div_eq_inv_mul] at h₁
  linarith only [h₁,div_le_div_of_nonneg_right hl hp.le]

theorem short_budgets (hs : Sector S R) (hx : SectorLaw S x₀)
    (hn : 2 ≤ n) (h₀ : W₀.pair.Bounded M₀)
    (hγ : VerySoft γ) (hb : b₀.Folded) (hd : ∀ z, W₀ z ≤ full b₀ γ z)
    (hf : LogSlice f c C a A L₀) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : 2*normalizedEntropy x₀ (tensorDensity f) +
      4*(36*L₀^2*b₀.betaTwo)*(momentAverage γ x₀ + 2*normalizedEntropy x₀ (tensorDensity f))*
        exp (shortExponent L₀ b₀.betaTwo)*t ≤ d₀) :
    let Y := fun r => (particleForm hn h₀).flow r x₀
    (∀ r ∈ Icc (0:ℝ) t, normalizedEntropy (Y r) (tensorDensity f) ≤ d₀) ∧
      (∫ r in (0:ℝ)..t, entropyLoss W₀ (Y r)) ≤ d₀ := by
  intro Y
  constructor
  · intro r hr
    have hz := hx.short_entropy hs hn h₀ hγ hb hd hf (t := r) ⟨hr.1,hr.2.trans ht.2⟩
    have hn₁ := (hx.thermal_balance hs hn h₀ hr.1).2.2
    have hm := momentAverage_nonneg γ hx.nonneg
    have hg := (hx.entropy hs hf.density hf.bounds).entropy_nonneg
    have hu := b₀.second_pos
    refine (le_add_of_nonneg_right hn₁).trans (hz.trans (le_trans ?_ hh))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.2 (by positivity))
  have he := hx.short_entropy hs hn h₀ hγ hb hd hf ht
  have hv := ((hx.flow hs hn h₀ ht.1).entropy hs hf.density hf.bounds).entropy_nonneg
  exact (le_add_of_nonneg_left hv).trans (he.trans hh)

end Tilt

end Matching

end FengWangKac.Boltzmann
