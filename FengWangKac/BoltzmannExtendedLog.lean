import FengWangKac.BoltzmannLogLoss

/-! # Extended logarithmic integrals under relabeling -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal

def extendedLog (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    {i l : Fin n} (hi : i ≠ l) : EReal :=
  ((∫⁻ z, ENNReal.ofReal ((W.particle hi).logFlux F (tensorDensity f) z)
    ∂(W.particle hi).law) : EReal) - ((W.particle hi).loss F (tensorDensity f) : EReal)

theorem extendedLog_bot {hi : i ≠ l} (h : (W.particle hi).loss F (tensorDensity f) = ∞) :
    extendedLog W F f hi = ⊥ := by
  rw [extendedLog,h,EReal.coe_ennreal_top,EReal.sub_top]

private theorem cast_finite {x : ℝ≥0∞} (h : x ≠ ∞) : (x.toReal : EReal) = (x : EReal) := by
  rw [← EReal.toReal_coe_ennreal]
  exact EReal.coe_toReal (fun he => h (EReal.coe_ennreal_eq_top_iff.mp he))
    (EReal.coe_ennreal_ne_bot x)

theorem LogFinite.extended {hi : i ≠ l} (hg : LogFinite W F f hi) :
    extendedLog W F f hi = (logPair W F (tensorDensity f) i l : EReal) := by
  rw [logPair_eq _ _ _ hi,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg.integrable,
    EReal.coe_sub,cast_finite hg.integrable.lintegral_lt_top.ne,
    ← Jump.loss_eq hg.support,cast_finite hg.loss_ne_top,extendedLog]

theorem loss_permute (W : Rate) (he : ExchangeableDensity F) (hf : PositiveDensity f)
    (hi : i ≠ l) (ρ : Equiv.Perm (Fin n)) :
    (W.particle hi).loss F (tensorDensity f) =
      (W.particle (ρ.injective.ne hi)).loss F (tensorDensity f) := by
  let e := MeasurableEquiv.prodCongr (relabel ρ) (MeasurableEquiv.refl Direction)
  rw [Jump.loss,Jump.loss,← (relabel_jump W hi ρ).lintegral_comp_emb e.measurableEmbedding
    ((W.particle hi).logLoss F (tensorDensity f))]
  apply lintegral_congr_ae
  let J := W.particle (ρ.injective.ne hi)
  filter_upwards [J.ae_first (he ρ),J.ae_target (he ρ)] with x hx hy
  have hs : F (e x).1 = F x.1 := hx
  have ht : F ((W.particle hi).target (e x)) = F (J.target x) := by
    rw [Rate.particle_target]
    change F (collide i l (x.1 ∘ ρ) x.2) = _
    rw [collide_permute]
    rw [show J.target x = collide (ρ i) (ρ l) x.1 x.2 from W.particle_target _ _] at hy ⊢
    exact hy
  change (W.particle hi).logLoss F (tensorDensity f) (e x) = J.logLoss F (tensorDensity f) x
  simp only [Jump.logLoss,Set.indicator,mem_setOf_eq,J,logFlux_eq W hf,hs,ht]
  rfl

theorem loss_common {j k : Fin n} (W : Rate) (he : ExchangeableDensity F)
    (hf : PositiveDensity f) (hi : i ≠ l) (hj : j ≠ k) :
    (W.particle hi).loss F (tensorDensity f) = (W.particle hj).loss F (tensorDensity f) := by
  obtain ⟨ρ,h₁,h₂⟩ := Sharp.Ghost.pair_permutation hi hj
  subst j k
  exact loss_permute W he hf hi ρ

end FengWangKac.Boltzmann
