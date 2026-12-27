import FengWangKac.BoltzmannConditionalEvent

/-! # Integration against the conditional density including zero fibers -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin m} {W : Rate} {e : Fin j ⊕ Fin m ≃ Fin n} {L : ℝ}

theorem weighted_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α → ℝ} {G : α × β → ℝ} {H : α → β → ℝ}
    (hi : Integrable G (μ.prod ν))
    (he : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, G (x,y) = p x * H x y) :
    Integrable (fun x => p x * ∫ y, H x y ∂ν) μ ∧
    (∫ x, p x * (∫ y, H x y ∂ν) ∂μ) = (∫ z, G z ∂μ.prod ν) ∧
    ∀ᵐ x ∂μ, p x ≠ 0 → Integrable (H x) ν := by
  have hh : (fun x => ∫ y, G (x,y) ∂ν) =ᵐ[μ] (fun x => p x * ∫ y, H x y ∂ν) := by
    filter_upwards [he] with x hx
    rw [← integral_const_mul]
    exact integral_congr_ae hx
  refine ⟨hi.integral_prod_left.congr hh,
    (integral_congr_ae hh.symm).trans (integral_prod _ hi).symm,?_⟩
  filter_upwards [he,hi.prod_right_ae] with x hx hv hp
  apply (hv.div_const (p x)).congr
  filter_upwards [hx] with y hy
  rw [hy,mul_div_cancel_left₀ _ hp]

theorem section_density (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin j ⊕ Fin m ≃ Fin n) :
    let J := F ∘ joinBlocks e
    ∀ᵐ x ∂volume, 0 ≤ leftMarginal J x ∧
      ∀ᵐ Y ∂volume, J (x,Y) = leftMarginal J x * conditional J x Y := by
  intro J
  have hj := hF.split hf e
  filter_upwards [hj.left_pair.nonneg,hj.integrable_joint.prod_right_ae,
    Measure.ae_ae_of_ae_prod hj.nonneg] with x hx hi hn
  refine ⟨hx,?_⟩
  rcases hx.eq_or_lt with hz|hp
  · have hh := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
    filter_upwards [hh] with Y hy
    change J (x,Y) = 0 at hy
    rw [hy,show leftMarginal J x = 0 from hz.symm,zero_mul]
  filter_upwards with Y
  rw [conditional,mul_div_cancel₀ _ hp.ne']

theorem section_mean (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin j ⊕ Fin m ≃ Fin n) (i : Fin m) {g : Velocity → ℝ}
    (hi : Integrable (fun V => F V * g (V (tailIndex e i)))) :
    let J := F ∘ joinBlocks e
    let B := fun x => marginalMean (conditional J x) i g
    Integrable (fun x => leftMarginal J x * B x) ∧
    (∫ x, leftMarginal J x * B x) = marginalMean F (tailIndex e i) g ∧
    ∀ᵐ x ∂volume, 0 < leftMarginal J x → Integrable (fun Y => conditional J x Y * g (Y i)) := by
  intro J B
  let G := fun V => F V * g (V (tailIndex e i))
  have hh : Integrable (G ∘ joinBlocks e) (volume.prod volume) :=
    (measurePreserving_joinBlocks e).integrable_comp_of_integrable hi
  have he : ∀ᵐ x ∂volume, ∀ᵐ Y ∂volume, (G ∘ joinBlocks e) (x,Y) =
      leftMarginal J x * (conditional J x Y * g (Y i)) := by
    filter_upwards [section_density hF hf e] with x hx
    filter_upwards [hx.2] with Y hy
    change J (x,Y) * g (joinBlocks e (x,Y) (e (.inr i))) = _
    change J (x,Y) = leftMarginal J x * conditional J x Y at hy
    simp only [hy,joinBlocks_apply,Sum.elim_inr,mul_assoc]
  obtain ⟨hi',he',ha⟩ := weighted_sections (p := leftMarginal J)
    (H := fun x Y => conditional J x Y * g (Y i)) hh he
  exact ⟨hi',he'.trans ((measurePreserving_joinBlocks e).integral_comp' G),
    ha.mono fun _ h hp => h hp.ne'⟩

end FengWangKac.Boltzmann
