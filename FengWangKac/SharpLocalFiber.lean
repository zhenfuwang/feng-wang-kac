import FengWangKac.SharpLocalSecond
import FengWangKac.SharpTailBasic

/-!
# A conditional power moment without a lower bound on the marginal

The integral of the full power density on each fiber factors into the
power density of the first block and a conditional moment. Taking the
p-th root before multiplying by the marginal cancels the denominator.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open JointEntropyPair

variable {N j m : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ} {p : ℝ}

theorem fiber_power (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin j ⊕ Fin m ≃ Fin N) (hi : Integrable (powerDensity F (tensorDensity f) p)) :
    let J := F ∘ joinBlocks e
    let W := powerDensity F (tensorDensity f) p ∘ joinBlocks e
    ∀ᵐ x ∂volume, 0 < leftMarginal J x →
      let Z := powerDensity (conditional J x) (tensorDensity f) p
      Integrable Z ∧ 0 ≤ (∫ y, Z y) ∧
      (∫ y, W (x,y)) =
        tensorDensity f x * (leftMarginal J x / tensorDensity f x) ^ p * (∫ y, Z y) := by
  intro J W
  have hW : Integrable W := ((measurePreserving_joinBlocks e).integrable_comp_emb
    (joinBlocks e).measurableEmbedding).mpr hi
  filter_upwards [hW.prod_right_ae,Measure.ae_ae_of_ae_prod (hF.split hf e).nonneg]
    with x hw hx
  intro hpos Z
  let d := leftMarginal J x / tensorDensity f x
  have htx := tensorDensity_pos hf.pos x
  have hd : 0 < d := div_pos hpos htx
  have he : (fun y => W (x,y)) =ᵐ[volume] fun y => (tensorDensity f x * d ^ p) * Z y := by
    filter_upwards [hx] with y hy
    change 0 ≤ J (x,y) at hy
    have hty := tensorDensity_pos hf.pos y
    have hq : 0 ≤ conditional J x y / tensorDensity f y :=
      div_nonneg (div_nonneg hy hpos.le) hty.le
    have hu : J (x,y) / (tensorDensity f x * tensorDensity f y) =
        d * (conditional J x y / tensorDensity f y) := by
      unfold d conditional
      field_simp
    simp only [W,Function.comp_apply,powerDensity,tensorDensity_joinBlocks,Z]
    change tensorDensity f x * tensorDensity f y *
      (J (x,y) / (tensorDensity f x * tensorDensity f y)) ^ p = _
    rw [hu,Real.mul_rpow hd.le hq]
    ring
  have hp : 0 < tensorDensity f x * d ^ p := by positivity
  have hz : Integrable Z := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp.ne') Z).mp (hw.congr he)
  refine ⟨hz,integral_nonneg_of_ae ?_,(integral_congr_ae he).trans (integral_const_mul _ _)⟩
  filter_upwards [hx] with y hy
  have hty := tensorDensity_pos hf.pos y
  change 0 ≤ J (x,y) at hy
  exact mul_nonneg hty.le (Real.rpow_nonneg (div_nonneg (div_nonneg hy hpos.le) hty.le) _)

theorem root_average {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z) (hp : 1 < p) :
    a * z ^ p⁻¹ ≤ b + b * (a / b) ^ p * z := by
  have hd : 0 < a/b := div_pos ha hb
  have hp' := zero_lt_one.trans hp
  let y := (a / b) ^ p * z
  have hy : 0 ≤ y := by unfold y; positivity
  have ht : y ^ p⁻¹ ≤ 1 + y := by
    rcases le_total y 1 with h|h
    · exact (Real.rpow_le_one hy h (by positivity)).trans (le_add_of_nonneg_right hy)
    exact (Real.rpow_le_self_of_one_le h (inv_le_one_of_one_le₀ hp.le)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hh := mul_le_mul_of_nonneg_left ht hb.le
  unfold y at hh
  rw [Real.mul_rpow (by positivity) hz,Real.rpow_rpow_inv hd.le hp'.ne',← mul_assoc,
    mul_div_cancel₀ _ hb.ne',mul_add,mul_one,← mul_assoc] at hh
  exact hh

end FengWangKac.Sharp
