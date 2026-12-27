import FengWangKac.BoltzmannGapIntegral
import FengWangKac.BoltzmannPairTrial

/-! # Bounds for the incoming part of the conditional collision -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}
variable {s D : ℝ}

def profileGap (a : Velocity → ℝ) (b : Pair → ℝ) (z : Pair) :=
  rootGap (b z) (product a a z)

def profileCost (s : ℝ) (a : Velocity → ℝ) (b : Pair → ℝ) (z : Pair) :=
  localCost s (a z.1) (a z.2) (b z)

def incomingBound (s : ℝ) (F : Configuration n → ℝ) (f : Velocity → ℝ) :=
  (s⁻¹-1) * blockD F f 2 + 2 * √(pairExcess F f) + 4 * blockD F f 1

namespace Profile

theorem independent_int (h : Profile F hf a b) :
    Integrable (product a a) (pairReference hf) := h.int_a.mul_prod h.int_a

theorem independent_mass (h : Profile F hf a b) :
    (∫ z, product a a z ∂pairReference hf) = 1 := by
  rw [pairReference]
  simp only [product,integral_prod_mul,h.mass,one_mul]

theorem gap (h : Profile F hf a b) :
    Integrable (profileGap a b) (pairReference hf) ∧
    (∫ z, profileGap a b z ∂pairReference hf) ≤ pairExcess F f := by
  rw [← h.information.2]
  exact integrated_gap h.int_b h.independent_int (ae_of_all _ h.nb)
    (ae_of_all _ fun _ => mul_nonneg (h.na _) (h.na _)) h.toTwoLabels.zeros h.information.1

theorem info_nonneg (h : Profile F hf a b) : 0 ≤ pairExcess F f :=
  (integral_nonneg (fun _ => gap_nonneg _ _)).trans h.gap.2

theorem pair_variation (h : Profile F hf a b) :
    (∫ z, |product a a z - b z| ∂pairReference hf) ≤ 2 * √(pairExcess F f) := by
  have he := variation_square h.int_b h.independent_int (ae_of_all _ h.nb)
    (ae_of_all _ fun _ => mul_nonneg (h.na _) (h.na _)) h.toTwoLabels.zeros
    h.toTwoLabels.mass_pair h.independent_mass h.information.1
  rw [h.information.2] at he
  simp_rw [abs_sub_comm (product a a _)]
  have hn := h.info_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hn]
  norm_num
  exact he

theorem single_variation (h : Profile F hf a b) :
    (∫ z, |a z - 1| ∂reference hf)^2 ≤ 4 * blockD F f 1 := by
  rw [← h.one_cost.2]
  exact variation_square h.int_a (integrable_const 1) (ae_of_all _ h.na)
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ h₀ => (one_ne_zero h₀).elim)
    h.mass (by simp) h.one_cost.1

theorem cost_nonneg (h : Profile F hf a b) (hs : 0 < s) (hs' : s ≤ 1) (z : Pair) :
    0 ≤ profileCost s a b z := by
  have hp := sub_nonneg.mpr (one_le_inv₀ hs |>.mpr hs')
  exact add_nonneg (add_nonneg (mul_nonneg hp (ell_nonneg (h.nb _) zero_lt_one))
    (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem incoming_cost (h : Profile F hf a b) (s : ℝ) :
    Integrable (profileCost s a b) (pairReference hf) ∧
    (∫ z, profileCost s a b z ∂pairReference hf) ≤ incomingBound s F f := by
  have hx := h.pair_cost.1.const_mul (s⁻¹-1)
  have hy := (h.independent_int.sub' h.int_b).abs
  have hz := (h.int_a.sub' (integrable_const 1)).abs
  have hw := hz.mul_prod hz
  refine ⟨(hx.add hy).add hw,?_⟩
  change (∫ z, ((s⁻¹-1) * ell (b z) 1 + |product a a z - b z|) +
    |a z.1-1| * |a z.2-1| ∂pairReference hf) ≤ _
  have he : (∫ z, |a z.1-1| * |a z.2-1| ∂pairReference hf) =
      (∫ v, |a v-1| ∂reference hf)^2 := by
    rw [pairReference,integral_prod_mul (fun z => |a z-1|) (fun z => |a z-1|),sq]
  rw [integral_add (hx.add'' hy) hw,integral_add hx hy,integral_const_mul,h.pair_cost.2,he]
  exact add_le_add (add_le_add le_rfl h.pair_variation) h.single_variation

end Profile
end FengWangKac.Boltzmann
