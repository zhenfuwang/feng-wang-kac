import FengWangKac.BoltzmannMeridian

/-! # Disintegration of surface measure by angle and uniform frame -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

theorem rotate_measurable {X : Type*} [MeasurableSpace X] {U : X → Frame}
    {e : X → Direction} (hU : Measurable U) (he : Measurable e) :
    Measurable (fun x => rotate (U x) (e x)) :=
  rotate_continuous.measurable.comp (hU.prodMk he)

theorem surface_frame {F : Direction → ℝ≥0∞} (hF : Measurable F) (e : Direction) :
    (∫⁻ σ, F σ ∂surface) = surface univ * ∫⁻ U, F (rotate U e) ∂uniformFrame := by
  have hi (U : Frame) : (∫⁻ σ, F (rotate U σ) ∂surface) = ∫⁻ σ, F σ ∂surface :=
    (turn_preserving (frameMap U)).lintegral_comp hF
  have hc (σ : Direction) : (∫⁻ U, F (rotate U σ) ∂uniformFrame) =
      ∫⁻ U, F (rotate U e) ∂uniformFrame := by
    have hd : dot σ σ = dot e e := by simp [dot,real_inner_self_eq_norm_sq]
    exact rotate_lintegral hd (fun a _ => F a)
  have hm : Measurable (fun p : Frame × Direction => F (rotate p.1 p.2)) :=
    hF.comp rotate_continuous.measurable
  have h := lintegral_lintegral_swap (μ := uniformFrame) (ν := surface)
    (f := fun U σ => F (rotate U σ)) hm.aemeasurable
  simp only [hi,hc,lintegral_const,measure_univ,mul_one] at h
  exact h.trans (mul_comm _ _)

def scatterPair (s : ℝ) (U : Frame) := (rotate U pole,rotate U (meridian s))

theorem measurable_scatterPair : Measurable (Function.uncurry scatterPair) :=
  (rotate_measurable measurable_snd measurable_const).prodMk
    (rotate_measurable measurable_snd (meridian_continuous.measurable.comp measurable_fst))

theorem scatter_cosine (s : ℝ) (U : Frame) :
    dot (scatterPair s U).1 (scatterPair s U).2 = cos s := by
  change ⟪frameMap U pole,frameMap U (meridian s)⟫_ℝ = _
  rw [LinearIsometryEquiv.inner_map_map]
  exact dot_meridian s

def angleSurface : Measure ℝ := surface.map (fun σ => arccos (dot pole σ))

instance angleSurface_finite : IsFiniteMeasure angleSurface :=
  Measure.isFiniteMeasure_map _ _

theorem surface_pair_average {F : Direction × Direction → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂surface.prod surface) =
      ∫⁻ e, ∫⁻ d, ∫⁻ U, F (rotate U e,rotate U d) ∂uniformFrame ∂surface ∂surface := by
  let G (U : Frame) (x : Direction × Direction) := F (rotate U x.1, rotate U x.2)
  have hm : Measurable (Function.uncurry G) := hF.comp
    ((rotate_measurable measurable_fst (measurable_fst.comp measurable_snd)).prodMk
      (rotate_measurable measurable_fst (measurable_snd.comp measurable_snd)))
  have hi (U) : (∫⁻ x, G U x ∂surface.prod surface) = ∫⁻ x, F x ∂surface.prod surface :=
    ((turn_preserving (frameMap U)).prod (turn_preserving (frameMap U))).lintegral_comp hF
  have h := lintegral_lintegral_swap (μ := uniformFrame) (ν := surface.prod surface)
    (f := G) hm.aemeasurable
  simp only [hi,lintegral_const,measure_univ,mul_one] at h
  exact h.trans (lintegral_prod _ (hm.lintegral_prod_left (μ := uniformFrame)).aemeasurable)

theorem surface_pair {F : Direction × Direction → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂surface.prod surface) =
      surface univ * ∫⁻ s, ∫⁻ U, F (scatterPair s U) ∂uniformFrame ∂angleSurface := by
  let G (s : ℝ) := ∫⁻ U, F (scatterPair s U) ∂uniformFrame
  have hG : Measurable G := (hF.comp measurable_scatterPair).lintegral_prod_right'
  have h (e : Direction) : (∫⁻ d, ∫⁻ U, F (rotate U e,rotate U d) ∂uniformFrame ∂surface) =
      ∫⁻ s, G s ∂angleSurface := by
    have ha : Measurable (fun σ => arccos (dot pole σ)) := measurable_arccos.comp (measurable_dot pole)
    rw [angleSurface,lintegral_map hG ha]
    refine Eq.trans ?_ (angular_lintegral (fun x => G (arccos x)) e pole)
    refine lintegral_congr fun d => ?_
    exact rotate_lintegral (dot_meridian_angle e d).symm (fun x y => F (x,y))
  rw [surface_pair_average hF]
  simp only [h,lintegral_const]
  exact mul_comm _ _

end FengWangKac.Boltzmann
