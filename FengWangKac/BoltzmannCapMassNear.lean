import FengWangKac.BoltzmannCapMassLocal

/-! # A quadratic bound on the full local collision contribution -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

def nearCost (γ G : ℝ) := slowCost γ G + (1/4:ℝ)^(γ+1) * G * (128*16^3)^2

theorem slowCost_nonneg (hγ : VerySoft γ) (hG : 0 ≤ G) : 0 ≤ slowCost γ G :=
  Appendix.ClassicalUpgrade.HigherOrder.series_nonneg (by unfold shellCost; positivity)
    (by linarith [hγ.1])

theorem nearCost_nonneg (hγ : VerySoft γ) (hG : 0 ≤ G) : 0 ≤ nearCost γ G :=
  add_nonneg (slowCost_nonneg hγ hG) (by positivity)

theorem local_bound (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hx : AtPeak f r x)
    (hr : 0 < r) (hL : 4 ≤ L) :
    |drift b γ f x r (localPairs x L r)| ≤
      nearCost γ G * L^6 * r^γ * sample (cap r) f x ^ 2 := by
  have hG := zero_le_one.trans hb.size
  have hL' : 1 ≤ L := by linarith
  rw [local_split hi hr hL]
  refine (abs_add_le _ _).trans ((add_le_add (slow_bound hi hf hb hγ hx hr)
    (fast_bound hi hf hb hγ hr hL)).trans ?_)
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg hf.nonneg)
      (cap_cover hf hr (show 1 ≤ 16*L by linarith) hx x) 2)
    (show 0 ≤ (r/4)^(γ+1)/r * G by positivity)
  have hl := mul_le_mul_of_nonneg_right (one_le_pow₀ hL' (n := 6))
    (mul_nonneg (mul_nonneg (slowCost_nonneg hγ hG) (Real.rpow_nonneg hr.le γ))
      (sq_nonneg (sample (cap r) f x)))
  rw [one_mul] at hl
  refine (add_le_add hl hh).trans_eq ?_
  rw [show r/4 = 1/4*r by ring,Real.mul_rpow (by positivity) hr.le,
    Real.rpow_add_one hr.ne',nearCost]
  field_simp

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
