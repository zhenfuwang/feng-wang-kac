import FengWangKac.BoltzmannSpin
import FengWangKac.BoltzmannScatteringMeasure
import FengWangKac.BoltzmannCutoff

/-! # Sampling the collision partner at a fixed incoming velocity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

abbrev Impact := Velocity × Direction

def drawAt (v : Velocity) (r : ℝ) (p : Direction × Direction) : Impact :=
  (v - r • (p.1 : Velocity),p.2)

theorem measurable_drawAt (v : Velocity) : Measurable (Function.uncurry (drawAt v)) :=
  (measurable_const.sub (measurable_fst.smul (measurable_subtype_coe.comp
    (measurable_fst.comp measurable_snd)))).prodMk (measurable_snd.comp measurable_snd)

theorem partner_polar (v : Velocity) : MeasurePreserving
    (fun z : Radius × (Direction × Direction) => drawAt v z.1 z.2)
    (radial.prod (surface.prod surface)) (volume.prod surface) := by
  have hp := (volume.measurePreserving_sub_left v).comp
    (polar_preserving.comp Measure.measurePreserving_swap)
  exact (hp.prod (MeasurePreserving.id surface)).comp
    (measurePreserving_prodAssoc radial surface surface).symm

def partnerRate (b : Angular) (γ : ℝ) (v : Velocity) (p : Impact) :=
  full b γ ((v,p.1),p.2)

theorem measurable_partnerRate (b : Angular) (γ : ℝ) (v : Velocity) :
    Measurable (partnerRate b γ v) :=
  (full b γ).measurable.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem partnerRate_draw (b : Angular) (γ : ℝ) (v : Velocity) (r : Radius)
    (p : Direction × Direction) :
    partnerRate b γ v (drawAt v r p) = (r:ℝ)^γ * b (dot p.1 p.2) := by
  have hr : relative (v,(drawAt v r p).1) = (r:ℝ) • (p.1:Velocity) := sub_sub_cancel _ _
  have hs : speed (v,(drawAt v r p).1) = (r:ℝ) := by
    rw [speed,hr,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg r.property.le]
  have hn := hs.trans_ne r.property.ne'
  have he : incoming (v,(drawAt v r p).1) = p.1 := by
    apply Subtype.ext
    rw [incoming_eq hn,hs,hr,inv_smul_smul₀ r.property.ne']
  rw [partnerRate,full_eq hn,hs,cosine,he]
  rfl

def partnerLaw (b : Angular) (γ : ℝ) (v : Velocity) : Measure Impact :=
  (volume.prod surface).withDensity (fun p => ENNReal.ofReal (partnerRate b γ v p))

def draw (v : Velocity) (s : ℝ) (x : Spin) : Impact :=
  drawAt v x.1 (scatterPair s x.2)

theorem measurable_draw (v : Velocity) : Measurable (Function.uncurry (draw v)) :=
  (measurable_drawAt v).comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_scatterPair.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

theorem partnerLaw_lintegral (b : Angular) (γ : ℝ) (v : Velocity) {F : Impact → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ p, F p ∂partnerLaw b γ v) =
      ∫⁻ r : Radius, ENNReal.ofReal ((r:ℝ)^γ) * (surface univ *
        ∫⁻ s, ∫⁻ U, F (draw v s (r,U)) ∂uniformFrame ∂angleMeasure b) ∂radial := by
  have hm := (measurable_partnerRate b γ v).ennreal_ofReal
  have hp := partner_polar v
  rw [partnerLaw,lintegral_withDensity_eq_lintegral_mul _ hm hF]
  simp only [Pi.mul_apply]
  rw [← hp.lintegral_comp (hm.mul hF)]
  refine (lintegral_prod _ ((hm.mul hF).comp hp.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun r => ?_
  have hw : Measurable (fun p => F (drawAt v (r:ℝ) p)) :=
    hF.comp ((measurable_drawAt v).comp (measurable_const.prodMk measurable_id))
  change _ = _ * (surface univ * ∫⁻ s, ∫⁻ U, F (drawAt v (r:ℝ) (scatterPair s U))
    ∂uniformFrame ∂angleMeasure b)
  rw [← weighted_surface_pair b hw,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  change ENNReal.ofReal (partnerRate b γ v (drawAt v (r:ℝ) p)) * _ = _
  rw [partnerRate_draw,ENNReal.ofReal_mul (Real.rpow_nonneg r.property.le _),mul_assoc]

def samples (b : Angular) (γ : ℝ) := (angleMeasure b).prod (spinLaw γ)

theorem draw_preserving (b : Angular) (γ : ℝ) (v : Velocity) :
    MeasurePreserving (Function.uncurry (draw v)) (samples b γ) (partnerLaw b γ v) := by
  refine ⟨measurable_draw v,Measure.ext_of_lintegral _ fun F hF => ?_⟩
  let G (s r : ℝ) := ∫⁻ U, F (draw v s (r,U)) ∂uniformFrame
  have hG : Measurable (Function.uncurry G) := by
    have hm : Measurable (fun p : (ℝ × ℝ) × Frame =>
        F (draw v p.1.1 (p.1.2,p.2))) := hF.comp ((measurable_draw v).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact hm.lintegral_prod_right'
  have hs : (∫⁻ s, ∫⁻ r, G s r ∂radialLaw γ ∂angleMeasure b) =
      ∫⁻ r, ∫⁻ s, G s r ∂angleMeasure b ∂radialLaw γ :=
    lintegral_lintegral_swap hG.aemeasurable
  rw [lintegral_map hF (measurable_draw v),partnerLaw_lintegral b γ v hF]
  refine (lintegral_prod _ (hF.comp (measurable_draw v)).aemeasurable).trans ?_
  refine Eq.trans ?_ (hs.trans ?_)
  · refine lintegral_congr fun s => ?_
    exact lintegral_prod _ (hF.comp ((measurable_draw v).comp
      (measurable_const.prodMk measurable_id))).aemeasurable
  rw [radialLaw_polar γ (hG.lintegral_prod_left (μ := angleMeasure b)),
     ← lintegral_const_mul' _ _ (measure_ne_top surface _)]
  exact lintegral_congr fun r => mul_left_comm _ _ _

theorem integral_preserving {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ρ : Measure Y}
    {k : X → Y} (hk : MeasurePreserving k μ ρ) {F : Y → E}
    (hF : AEStronglyMeasurable F ρ) :
    (∫ x, F (k x) ∂μ) = ∫ y, F y ∂ρ := by
  rw [← hk.map_eq] at hF ⊢
  exact (integral_map hk.measurable.aemeasurable hF).symm

end FengWangKac.Boltzmann
