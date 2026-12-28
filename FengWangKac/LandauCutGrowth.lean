import FengWangKac.LandauCutCoefficients
import FengWangKac.LandauCutBarrier
import FengWangKac.LandauPieceWeight

/-! # Comparison for a forced scalar inequality on positive spatial contacts -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def Growth (n : ℕ) (K L : ℝ) (f : Velocity → ℝ) (x : Velocity) (X : ℝ) :=
  ∃ (S : DiffusionFrame) (α : ℝ), frameTrace S ≤ L ∧ α ∈ Icc (0:ℝ) 1 ∧
    X ≤ α * frameLaplacian S f x + K*(f x + weight n x)

theorem Growth.contact (hg : Growth n K L f x X) (hk : 0 < K) (hl : 0 < L)
    (hc : 0 < C) (hb : ∀ S y, |frameLaplacian S (weight n) y| ≤ C*frameTrace S*weight n y)
    (hf : ContDiff ℝ ∞ f) (hm : 1 < M) (hd : ∀ y, f y ≤ M*weight n y)
    (hx : f x = M*weight n x) : X < (C*L+2*K+1)*f x := by
  obtain ⟨S,α,hs,ha,hh⟩ := hg
  have hw := weight_pos n x
  have hm' := zero_lt_one.trans hm
  have hp : 0 < f x := hx.symm ▸ mul_pos hm' hw
  have hm₁ : weight n x ≤ f x := hx.symm ▸ le_mul_of_one_le_left hw.le hm.le
  have hw' := c2 (weight_smooth n)
  have hmax : ∀ y, f y - M*weight n y ≤ f x - M*weight n x := by
    intro y
    rw [hx,sub_self]
    exact sub_nonpos.mpr (hd y)
  have ht := frameLaplacian_le_at_max (c2 hf) (contDiff_const.mul hw') hmax S
  rw [laplacian_scale hw'] at ht
  have hv : frameLaplacian S f x ≤ C*L*f x := by
    refine ht.trans (le_trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hb S x)) hm'.le) ?_)
    rw [hx,show C*L*(M*weight n x) = M*(C*L*weight n x) by ring]
    gcongr
  have h₁ := (mul_le_mul_of_nonneg_left hv ha.1).trans
    (mul_le_of_le_one_left (by positivity) ha.2)
  linarith only [hh,h₁,mul_le_mul_of_nonneg_left hm₁ hk.le,hp]

def Evolves (n : ℕ) (K L s τ : ℝ) (u : ℝ → Velocity → ℝ) :=
  ∀ t ∈ Ioc s τ, ∀ x, 0 < u t x →
    ∃ X, HasDerivWithinAt (fun r => u r x) X (Icc s τ) t ∧ Growth n K L (u t) x X

end Cut

end Landau

end FengWangKac
