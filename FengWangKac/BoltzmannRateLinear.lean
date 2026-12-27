import FengWangKac.BoltzmannCancellation
import FengWangKac.BoltzmannProjection

/-! # Decomposition of a rate and of the corresponding first projection -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j k : Fin n} {U V W : Rate} {c d L M : ℝ}
variable {f : Velocity → ℝ} {F G : Configuration n → ℝ}

def Combination (W U V : Rate) (c d : ℝ) : Prop := ∀ z, W z = c * U z + d * V z

def Rate.combine (U V : Rate) (hc : 0 ≤ c) (hd : 0 ≤ d) : Rate where
  value z := c * U z + d * V z
  measurable := (measurable_const.mul U.measurable).add (measurable_const.mul V.measurable)
  nonneg z := add_nonneg (mul_nonneg hc (U.nonneg z)) (mul_nonneg hd (V.nonneg z))
  reverse_eq z := by rw [U.reverse_eq,V.reverse_eq]
  exchange_eq z := by rw [U.exchange_eq,V.exchange_eq]

theorem Rate.combine_eq (U V : Rate) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Combination (U.combine V hc hd) U V c d := fun _ => rfl

theorem linear_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {x y z : α → ℝ} (he : ∀ p, z p = c * x p + d * y p)
    (hx : Integrable x μ) (hy : Integrable y μ) :
    (∫ p, z p ∂μ) = c * (∫ p, x p ∂μ) + d * ∫ p, y p ∂μ := by
  simp_rw [he]
  rw [integral_add (hx.const_mul _) (hy.const_mul _),integral_const_mul,integral_const_mul]

namespace Combination

theorem bounded (h : Combination W U V c d) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : U.pair.Bounded L) (hv : V.pair.Bounded M) :
    W.pair.Bounded (c * L + d * M) := by
  refine ⟨add_nonneg (mul_nonneg hc hu.nonneg) (mul_nonneg hd hv.nonneg),?_,?_⟩
  · intro p
    exact (((hu.integrable p).const_mul c).add ((hv.integrable p).const_mul d)).congr
      (ae_of_all _ fun σ => (h (p,σ)).symm)
  intro p
  exact (linear_integral (z := fun σ => W (p,σ)) (fun σ => h (p,σ))
    (hu.integrable p) (hv.integrable p)).le.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hu.bound p) hc) (mul_le_mul_of_nonneg_left (hv.bound p) hd))

theorem generator (h : Combination W U V c d) (hu : PairIntegrable U f)
    (hv : PairIntegrable V f) :
    ∀ᵐ p ∂volume, W.pair.generator (product f f) p =
      c * U.pair.generator (product f f) p + d * V.pair.generator (product f f) p := by
  filter_upwards [(U.pair.law_integrable.mp hu).prod_right_ae,
    (V.pair.law_integrable.mp hv).prod_right_ae] with p hp hq
  apply linear_integral _ hp hq
  intro σ
  change W (p,σ) * W.pair.move (product f f) (p,σ) =
    c * (U (p,σ) * W.pair.move (product f f) (p,σ)) +
      d * (V (p,σ) * W.pair.move (product f f) (p,σ))
  rw [h,add_mul,mul_assoc,mul_assoc]

theorem projected (h : Combination W U V c d) (hf : PositiveDensity f)
    (hu : PairIntegrable U f) (hv : PairIntegrable V f) :
    ∀ᵐ v ∂volume, projection W f v = c * projection U f v + d * projection V f v := by
  filter_upwards [hu.generator.prod_right_ae,hv.generator.prod_right_ae,
    Measure.ae_ae_of_ae_prod (h.generator hu hv)] with v h₁ h₂ h₃
  apply mul_right_cancel₀ (hf.pos v).ne'
  rw [add_mul,mul_assoc,mul_assoc,projection_product hf,projection_product hf,
    projection_product hf,Q,Q,Q,← integral_const_mul,← integral_const_mul,
    ← integral_add (h₁.const_mul c) (h₂.const_mul d)]
  exact integral_congr_ae h₃

theorem first (h : Combination W U V c d) (hf : PositiveDensity f)
    (hu : PairIntegrable U f) (hv : PairIntegrable V f) (F : Configuration n → ℝ)
    (k : Fin n) :
    ∀ᵐ X ∂volume, F X * projection W f (X k) =
      c * (F X * projection U f (X k)) + d * (F X * projection V f (X k)) := by
  filter_upwards [(Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure Velocity))
    (i := k)).eventually (h.projected hf hu hv)] with X hX
  rw [hX,mul_add,mul_left_comm (F X) c,mul_left_comm (F X) d]

end Combination
end FengWangKac.Boltzmann
