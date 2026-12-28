import FengWangKac.LandauBootstrapLayer

/-! # Products of bounded coefficients and decaying densities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bootstrap

open Cut
variable {U : Set ℝ} {F : ℝ → Velocity → ℝ}

theorem Layer.mul (h : Layer N U u) (h' : Layer m₀ U b) :
    Layer m₀ U (fun t x => u t x * b t x) where
  spatial := h.spatial.mul h'.spatial
  bounds n := by
    obtain ⟨K,hK,hk⟩ := h.bounds n
    obtain ⟨L,hL,hl⟩ := h'.bounds n
    refine ⟨2^n*(K*L),by positivity,?_⟩
    intro t ht I hi x
    have hw := weight_pos m₀ x
    rw [mul_assoc,mul_assoc K]
    refine Walk.product_bound (h.spatial.regular _ ht) (h'.spatial.regular _ ht)
      hi (by positivity) fun J P hj => ?_
    exact mul_le_mul ((hk t ht J (by omega) x).trans
      (mul_le_of_le_one_right hK.le (weight_one _ _))) (hl t ht P (by omega) x)
      (abs_nonneg _) hK.le

def Rate (U : Set ℝ) (u b : ℝ → Velocity → ℝ) :=
  ∀ t ∈ U, ∀ x, HasDerivAt (fun r => u r x) (b t x) t

theorem Rate.integral (h : Rate U u b) (hb : Spatial U b) (hi : Icc s T ⊆ U)
    (ht : t ∈ Icc s T) (x : Velocity) :
    u t x = u s x + ∫ p in s..t, b p x := by
  have hh := (Icc_subset_Icc_right ht.2).trans hi
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => u r x)
    (f' := fun r => b r x) (fun r hr => h r (hh (by rwa [uIcc_of_le ht.1] at hr)) x)
    (((hb.time x).mono hh).intervalIntegrable_of_Icc ht.1)
  rw [he]
  ring

end Bootstrap

end Landau

end FengWangKac
