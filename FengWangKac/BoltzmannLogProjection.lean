import FengWangKac.BoltzmannSplitJump
import FengWangKac.BoltzmannProfileMap

/-! # Projecting a logarithmic collision term onto the colliding pair -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}

/-- Finiteness of the logarithmic contribution alone does not require finite
dissipation. A positive source must have a positive target almost everywhere. -/
structure LogFinite (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    {i l : Fin n} (hi : i ≠ l) : Prop where
  support : ∀ᵐ z ∂(W.particle hi).law, 0 < F z.1 → 0 < F ((W.particle hi).target z)
  integrable : Integrable ((W.particle hi).logFlux F (tensorDensity f)) (W.particle hi).law

theorem FiniteProduction.log_finite {k : Fin n} (h : FiniteProduction W F f k) (hi : i ≠ l) :
    LogFinite W F f hi := ⟨(h.pair i l hi).support,(h.pair i l hi).logarithm⟩

def projectedLog (q : Pair → ℝ) (f : Velocity → ℝ) (x : Event) :=
  logJump (q (before x)) (q (after x)) (gainRatio f x)

theorem Profile.section_data (h : Profile F hf a b) (hi : i ≠ l) :
    ∀ᵐ p ∂volume, let u := fun y => F ((separate hi).symm (p,y))
    Integrable u ∧ (∀ᵐ y ∂volume, 0 ≤ u y) ∧ (∫ y, u y) = pairDensity f b p := by
  have hp := (separate_preserving hi).symm
  have hj : Integrable (F ∘ (separate hi).symm) ((volume : Measure Pair).prod volume) :=
    (hp.integrable_comp_emb (separate hi).symm.measurableEmbedding).mpr h.particle.integrable_left
  have hn : ∀ᵐ z ∂(volume : Measure Pair).prod volume, 0 ≤ F ((separate hi).symm z) :=
    hp.quasiMeasurePreserving.ae h.particle.nonneg
  filter_upwards [hj.prod_right_ae,Measure.ae_ae_of_ae_prod hn,h.separated hi]
    with p ht hn' he using ⟨ht,hn',he⟩

theorem Profile.log_projection (h : Profile F hf a b) {hi : i ≠ l}
    (hg : LogFinite W F f hi) :
    ∃ g : Event → ℝ, Integrable g W.pair.law ∧
      (∫ x, g x ∂W.pair.law) = logPair W F (tensorDensity f) i l ∧
      ∀ᵐ x ∂W.pair.law, (0 < pairDensity f b (before x) → 0 < pairDensity f b (after x)) ∧
        g x ≤ projectedLog (pairDensity f b) f x := by
  let P := (W.particle hi).logFlux F (tensorDensity f)
  let J := P ∘ (splitEvent hi).symm
  have hp := (split_jump W hi).symm
  have hj : Integrable J (W.pair.law.prod volume) :=
    (hp.integrable_comp_emb (splitEvent hi).symm.measurableEmbedding).mpr hg.integrable
  refine ⟨_,hj.integral_prod_left,?_,?_⟩
  · rw [logPair_eq _ _ _ hi]
    exact (integral_prod J hj).symm.trans (hp.integral_comp' P)
  have hs := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hg.support)
  have ht := W.pair.ae_target (h.section_data hi)
  simp only [Rate.pair_target] at ht
  filter_upwards [hj.prod_right_ae,hs,W.pair.ae_first (h.section_data hi),ht]
    with x hx hs' h₁ h₂
  let u := fun y => F ((separate hi).symm (before x,y))
  let v := fun y => F ((separate hi).symm (after x,y))
  have hh : ∀ᵐ y ∂volume, 0 < u y → 0 < v y := by
    filter_upwards [hs'] with y hy
    rw [jump_before,jump_after] at hy
    exact hy
  have he : (fun y => J (x,y)) = (fun y => logJump (u y) (v y) (gainRatio f x)) :=
    funext (split_logFlux W hf hi F x)
  have hu : Integrable u := h₁.1
  have hv : Integrable v := h₂.1
  rw [he] at hx
  have hpos := integral_positive_target hu hv h₁.2.1 h₂.2.1 hh
  have hlog := log_sum hu hv h₁.2.1 h₂.2.1 hh (gainRatio_pos hf x) hx
  have eu : (∫ y, u y) = pairDensity f b (before x) := h₁.2.2
  have ev : (∫ y, v y) = pairDensity f b (after x) := h₂.2.2
  rw [eu,ev] at hpos hlog
  exact ⟨hpos,(integral_congr_ae (Eventually.of_forall (congrFun he))).le.trans hlog⟩

end FengWangKac.Boltzmann
