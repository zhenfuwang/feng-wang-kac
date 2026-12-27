import FengWangKac.BoltzmannConditionalIntegral

/-! # Conditional logarithmic flux and its exact integral -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin m} {W : Rate} {e : Fin j ⊕ Fin m ≃ Fin n} {L : ℝ}

theorem section_flux (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (W : Rate) (e : Fin j ⊕ Fin m ≃ Fin n) (hi : i ≠ l) :
    let J := F ∘ joinBlocks e
    ∀ᵐ x ∂volume, ∀ᵐ z ∂(W.particle hi).law,
      (W.particle (tail_ne e hi)).logFlux F (tensorDensity f) (joinAttempt e (x,z)) =
      leftMarginal J x * (W.particle hi).logFlux (conditional J x) (tensorDensity f) z := by
  intro J
  filter_upwards [section_density hF hf e] with x hx
  have hs : ∀ᵐ Y ∂volume, J (x,Y) = leftMarginal J x * conditional J x Y := hx.2
  filter_upwards [(W.particle hi).ae_first hs,(W.particle hi).ae_target hs] with z hz ht
  rw [joined_log W hf e hi,logFlux_eq W hf,logFlux_eq W hf]
  change logJump (J (x,z.1)) (J (x,(W.particle hi).target z)) _ = _
  rw [hz,ht]
  rcases (show 0 ≤ leftMarginal J x from hx.1).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_mul,logJump,zero_mul]
  exact logJump_scale _ _ _ h

theorem LogFinite.section_support {hi : i ≠ l} (hg : LogFinite W F f (tail_ne e hi)) :
    let J := F ∘ joinBlocks e
    ∀ᵐ x ∂volume, 0 < leftMarginal J x →
      ∀ᵐ z ∂(W.particle hi).law, 0 < conditional J x z.1 →
        0 < conditional J x ((W.particle hi).target z) := by
  intro J
  have hh := Measure.ae_ae_of_ae_prod ((join_jump W e hi).quasiMeasurePreserving.ae hg.support)
  filter_upwards [hh] with x hx hp
  filter_upwards [hx] with z hz h
  rw [target_join W e x z hi] at hz
  exact div_pos (hz ((div_pos_iff_of_pos_right hp).mp h)) hp

theorem LogFinite.section_log {hi : i ≠ l} (hg : LogFinite W F f (tail_ne e hi))
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f) :
    let J := F ∘ joinBlocks e
    let A := fun x => logPair W (conditional J x) (tensorDensity f) i l
    Integrable (fun x => leftMarginal J x * A x) ∧
      (∫ x, leftMarginal J x * A x) = logPair W F (tensorDensity f) (tailIndex e i)
        (tailIndex e l) ∧
      ∀ᵐ x ∂volume, 0 < leftMarginal J x → LogFinite W (conditional J x) f hi := by
  intro J A
  let P := (W.particle (tail_ne e hi)).logFlux F (tensorDensity f)
  let H := fun x => (W.particle hi).logFlux (conditional J x) (tensorDensity f)
  have hp := join_jump W e hi
  have hj : Integrable (P ∘ joinAttempt e) (volume.prod (W.particle hi).law) :=
    hp.integrable_comp_of_integrable hg.integrable
  obtain ⟨hv,he,ha⟩ := weighted_sections (p := leftMarginal J) (H := H) hj
    (section_flux hF hf W e hi)
  have hA : A = fun x => ∫ z, H x z ∂(W.particle hi).law :=
    funext fun _ => logPair_eq W _ _ hi
  rw [hA,logPair_eq W _ _ (tail_ne e hi)]
  refine ⟨hv,he.trans (hp.integral_comp' P),?_⟩
  filter_upwards [hg.section_support,ha] with x hx hx' h
  exact ⟨hx h,hx' h.ne'⟩

end FengWangKac.Boltzmann
