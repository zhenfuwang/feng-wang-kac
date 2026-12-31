import FengWangKac.BoltzmannHSEanReserve

/-! # Integrated cost of distant partners -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

def farCost (ν₀ B G L A r : ℝ) :=
  (minorCost A L G r + wideCost G*A^(-ν₀))*B

def source (G B : ℝ) := slabCost G B * (2*B)

theorem minorCost_nn (hA : 1 ≤ A) (hL : 1 ≤ L) (hG : 1 ≤ G) (r : ℝ) :
    0 ≤ minorCost A L G r :=
  add_nonneg (div_nonneg (freezing_nn hA hG) (zero_le_one.trans hL))
    (mul_nonneg (taper_nn hA hG) (Real.sqrt_nonneg _))

theorem farCost_nn (hA : 1 ≤ A) (hL : 1 ≤ L) (hG : 1 ≤ G) (hB : 1 ≤ B)
    (ν₀ r : ℝ) : 0 ≤ farCost ν₀ B G L A r :=
  mul_nonneg (add_nonneg (minorCost_nn hA hL hG r)
    (mul_nonneg (wide_nn_cost hG) (by positivity))) (zero_le_one.trans hB)

theorem source_nn (hG : 1 ≤ G) (hB : 1 ≤ B) : 0 ≤ source G B :=
  mul_nonneg (slab_cost_nn hG hB) (by positivity)

def charge (γ ν₀ B G L A r Z : ℝ) (f : Velocity → ℝ) (x w : Velocity) :=
  (minorCost A L G r + wideCost G * A^(-ν₀)) * Z * weightedMass f x ν₀ w +
    slabCost G B * r^(3+ν₀) * (f w * fee γ (x,w))

theorem charge_expected (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hs : Separation K A L r) (hx : ‖x‖ ≤ X) (hZ : 0 ≤ Z) :
    Expected volume (charge γ ν₀ B G L A r Z f x)
      (farCost ν₀ B G L A r * P * Z + source G B * r^(3+ν₀)*P) := by
  have hr := hs.positive
  have hA := hs.mid
  have hG := hb.size
  have h₁ := add_nonneg (minorCost_nn hs.mid hs.long hG r)
    (mul_nonneg (wide_nn_cost hG) (by positivity : 0 ≤ A^(-ν₀)))
  have hi := (hf.near (by linarith : ‖x‖ ≤ X+1)).scale (mul_nonneg h₁ hZ)
  have hj := (hf.fee_close hγ (by linarith : ‖x‖ ≤ X+1)).scale
    (mul_nonneg (slab_cost_nn hG hf.one) (by positivity : 0 ≤ r^(3+ν₀)))
  exact (hi.add hj).trans (le_of_eq (by unfold farCost source; ring))

theorem charge_nn (hb : Charges b ν₀ G)
    (hf : Slice f ν₀ X B P) (hs : Separation K A L r) (hZ : 0 ≤ Z)
    (γ : ℝ) (x w : Velocity) : 0 ≤ charge γ ν₀ B G L A r Z f x w := by
  have hr := hs.positive
  have hA := hs.mid
  have hG := hb.size
  have h₁ := add_nonneg (minorCost_nn hs.mid hs.long hG r)
    (mul_nonneg (wide_nn_cost hG) (by positivity : 0 ≤ A^(-ν₀)))
  exact add_nonneg (mul_nonneg (mul_nonneg h₁ hZ) (hf.weighted_nn x w))
    (mul_nonneg (mul_nonneg (slab_cost_nn hG hf.one) (by positivity))
      (mul_nonneg (hf.basic.nonneg w) (fee_nn _ _)))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
