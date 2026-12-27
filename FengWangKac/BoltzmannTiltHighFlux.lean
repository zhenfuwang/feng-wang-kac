import FengWangKac.BoltzmannTiltTailCarre

/-! # Cost of the initial product flux on the invariant high energy subrate -/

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

def highPrice (b : Angular) (L R₀ d a : ℝ) :=
  highCost b L R₀ * (2*((d+d)/(a/2/2)))

theorem high_price (hf : LogSlice f c C a A L) (hF : EntropyPair F (tensorDensity f))
    (hn : 2 ≤ n) (hh : normalizedEntropy F (tensorDensity f) ≤ d)
    (ht : tailBudget R C a ≤ d) (b : Angular) (R₀ : ℝ) :
    ((n:ℝ)⁻¹ * highCost b L R₀) * expectation F (pairAverage (pairTail R)) ≤
      highPrice b L R₀ d a := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu : (∫ X, entropyDensity F (tensorDensity f) X) ≤ n*d := (inv_mul_le_iff₀ hnp).mp hh
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ha := hf.bounds.decay
  have he : expectation F (pairAverage (pairTail R)) ≤ n * (2*((d+d)/(a/2/2))) := by
    refine (tail_expected hf.density hf.bounds hF hn R).trans ?_
    have hz := add_le_add hu (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n))
    rw [← mul_add] at hz
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz
      (by positivity : 0 ≤ a/2/2)) two_pos.le).trans_eq ?_
    ring
  refine (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by positivity) (highCost_nonneg _ _ _))).trans_eq ?_
  rw [mul_comm (n:ℝ)⁻¹, mul_assoc,inv_mul_cancel_left₀ hn']
  rfl

theorem high_flux (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hw : SoftPart b₀ γ W K) (ha : AboveEnergy W (2+R^2))
    (hn : 2 ≤ n) (hS : Sector S R₀) (hx : SectorLaw S x₀)
    (hh : normalizedEntropy x₀ (tensorDensity f) ≤ d) (ht : tailBudget R C a ≤ d) :
    (n:ℝ)⁻¹ * flux W x₀ f ≤ highPrice b₀ L R₀ d a := by
  have hF := hx.entropy hS hf.density hf.bounds
  have hi := (pairAverage_integral (K := pairTail R) (F := ⇑x₀)
    (fun i j _ => tail_integrable hF hf.bounds hf.density R i j)).1
  have hc := hx.drift hS hn hw.bounded (SectorObservable.initial hS hf)
    (fun V hv => high_carre hf hγ hw.folded hw.dominated ha hn hS hv) hi (-1)
  rw [thermal_flux hS hx hn hw.bounded hf]
  exact le_trans (by linarith only [hc]) (high_price hf hF hn hh ht b₀ R₀)

end Tilt

end Matching

end FengWangKac.Boltzmann
