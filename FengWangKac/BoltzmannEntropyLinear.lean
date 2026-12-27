import FengWangKac.BoltzmannRateLinear
import FengWangKac.BoltzmannEntropyIdentity

/-! # Linearity of the two entropy functionals in the collision rate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j k : Fin n} {U V W : Rate} {c d L M : ℝ}
variable {f : Velocity → ℝ} {F G : Configuration n → ℝ}

theorem linear_pairs {A B D : Fin n → Fin n → ℝ}
    (he : ∀ i j, i < j → A i j = c * B i j + d * D i j) :
    pairs A = c * pairs B + d * pairs D := by
  rw [pairs_agree (B := fun i j => c * B i j + d * D i j) he]
  simp only [pairs,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split <;> simp

namespace Combination

theorem particle_integral (h : Combination W U V c d) (hij : i ≠ j)
    (g : Attempt n → ℝ) (hu : Integrable g (U.particle hij).law)
    (hv : Integrable g (V.particle hij).law) :
    (∫ x, g x ∂(W.particle hij).law) =
      c * (∫ x, g x ∂(U.particle hij).law) + d * ∫ x, g x ∂(V.particle hij).law := by
  rw [Jump.law_integral,Jump.law_integral,Jump.law_integral]
  apply linear_integral _ ((U.particle hij).law_integrable.mp hu)
    ((V.particle hij).law_integrable.mp hv)
  intro x
  change W (event i j x) * g x =
    c * (U (event i j x) * g x) + d * (V (event i j x) * g x)
  rw [h,add_mul,mul_assoc,mul_assoc]

theorem production_eq (h : Combination W U V c d) (hf : PositiveDensity f)
    (hu : PairIntegrable U f) (hv : PairIntegrable V f)
    (h₁ : FiniteProduction U F f k) (h₂ : FiniteProduction V F f k) :
    production W F f k = c * production U F f k + d * production V F f k := by
  have he : marginalMean F k (projection W f) =
      c * marginalMean F k (projection U f) + d * marginalMean F k (projection V f) := by
    rw [marginalMean,marginalMean,marginalMean,integral_congr_ae (h.first hf hu hv F k),
      integral_add (h₁.first.const_mul c) (h₂.first.const_mul d),
      integral_const_mul,integral_const_mul]
  have hh (i j : Fin n) (hi : i < j) : logPair W F (tensorDensity f) i j =
      c * logPair U F (tensorDensity f) i j + d * logPair V F (tensorDensity f) i j := by
    rw [logPair_eq _ _ _ hi.ne,logPair_eq _ _ _ hi.ne,logPair_eq _ _ _ hi.ne]
    exact h.particle_integral hi.ne ((W.particle hi.ne).logFlux F (tensorDensity f))
      (h₁.pair i j hi.ne).logarithm (h₂.pair i j hi.ne).logarithm
  rw [production,production,production,he,linear_pairs hh]
  ring

theorem dissipation_eq (h : Combination W U V c d)
    (h₁ : FiniteProduction U F f k) (h₂ : FiniteProduction V F f k) :
    dissipation W F f = c * dissipation U F f + d * dissipation V F f := by
  have hh (i j : Fin n) (hi : i < j) : costPair W F (tensorDensity f) i j =
      c * costPair U F (tensorDensity f) i j + d * costPair V F (tensorDensity f) i j := by
    rw [costPair_eq _ _ _ hi.ne,costPair_eq _ _ _ hi.ne,costPair_eq _ _ _ hi.ne]
    exact h.particle_integral hi.ne ((W.particle hi.ne).costFlux F (tensorDensity f))
      (h₁.pair i j hi.ne).cost (h₂.pair i j hi.ne).cost
  rw [dissipation,dissipation,dissipation,linear_pairs hh]
  ring

end Combination
end FengWangKac.Boltzmann
