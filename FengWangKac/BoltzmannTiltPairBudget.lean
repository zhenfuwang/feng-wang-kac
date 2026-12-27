import FengWangKac.BoltzmannTiltPairGap

/-! # From a one-sided likelihood deficit to the marginal L1 estimate -/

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

def pairBudget (C a R K δ : ℝ) := 2*(2*K*δ+capBudget C a * exp (-(a/2)*R^2))

theorem Rounded.distance (hw : Clock W B) (hf : LogSlice f c C a A L)
    (h : Rounded f (core (updated W B f) D R) Q K δ)
    (hd : 0 ≤ δ) :
    (∫ p, |pairDensity f Q p - pairDensity f (updated W B f) p|) ≤ pairBudget C a R K δ := by
  obtain ⟨hi,hi'⟩ := update_mass hw hf.density (slice_test hf)
  have hj := pairDensity_integrable hf.density h.law.test
  have hu := hi.const_mul (2*K*δ)
  have hv := capTail_int C R hf.bounds.decay
  have hk := hj.sub' hi
  have hm := (hu.add'' hv).const_mul 2
  refine (integral_mono hk.abs (hk.add'' hm) (fun p => ?_)).trans_eq ?_
  · have he := h.deficit hw hf hd p
    have hh := h.spatial.slope
    have ht : 0 ≤ 2*K*δ*pairDensity f (updated W B f) p + capTail C a R p := by
      have hp : 0 ≤ updated W B f p :=
        (by norm_num : (0:ℝ) ≤ 1/2).trans (updated_lower hw hf.density p)
      have hpos := product_pos hf.density p
      unfold pairDensity capTail pairBell
      positivity
    exact abs_le.mpr ⟨by linarith only [he],by linarith only [ht]⟩
  rw [integral_add hk hm,integral_sub hj hi,integral_const_mul,integral_add hu hv,
    integral_const_mul,capTail_mass,normalized_pair_mass h.law,hi']
  unfold pairBudget
  ring

def rowDensity (f : Velocity → ℝ) (Q : Pair → ℝ) (x : Velocity) := partner f Q x * f x

theorem row_integrable (hf : PositiveDensity f) (hi : Integrable (pairDensity f Q)) :
    Integrable (rowDensity f Q) := by
  unfold rowDensity
  simp_rw [partner_eq hf]
  exact hi.integral_prod_left

theorem row_contraction (hf : PositiveDensity f) (hi : Integrable (pairDensity f Q))
    (hj : Integrable (pairDensity f P)) :
    (∫ x, |rowDensity f Q x - rowDensity f P x|) ≤
      ∫ p, |pairDensity f Q p - pairDensity f P p| := by
  have hh := (hi.sub' hj).abs
  refine le_trans ?_ (integral_prod _ hh).symm.le
  refine integral_mono_ae ((row_integrable hf hi).sub' (row_integrable hf hj)).abs
    hh.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with x hx hy
  rw [rowDensity,rowDensity,partner_eq hf,partner_eq hf,← integral_sub hx hy]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := (volume : Measure Velocity))
    (fun y => pairDensity f Q (x,y) - pairDensity f P (x,y))

end Tilt

end Matching

end FengWangKac.Boltzmann
