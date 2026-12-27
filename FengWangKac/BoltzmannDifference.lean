import FengWangKac.BoltzmannL2

/-! # The collision increment as a bounded operator between real L² spaces -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}


namespace Jump.Bounded

variable {J : Jump μ} {L : ℝ}

def increment (hb : J.Bounded L) (f : Space μ) : Space J.law :=
  (hb.move_L2 f).toLp (J.move f)

theorem increment_ae (hb : J.Bounded L) (f : Space μ) :
    ⇑(hb.increment f) =ᵐ[J.law] J.move f :=
  (hb.move_L2 f).coeFn_toLp

def linear (hb : J.Bounded L) : Space μ →ₗ[ℝ] Space J.law where
  toFun := hb.increment
  map_add' f g := by
    apply Lp.ext
    filter_upwards [hb.increment_ae (f+g),Lp.coeFn_add (hb.increment f) (hb.increment g),
      hb.increment_ae f,hb.increment_ae g,J.ae_first (Lp.coeFn_add f g),
      J.ae_target (Lp.coeFn_add f g)] with z hz he hf hg hs ht
    simp only [hz,he,Pi.add_apply,hf,hg,Jump.move,ht,hs]
    ring
  map_smul' r f := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [hb.increment_ae (r • f),Lp.coeFn_smul r (hb.increment f),
      hb.increment_ae f,J.ae_first (Lp.coeFn_smul r f),
      J.ae_target (Lp.coeFn_smul r f)] with z hz he hf hs ht
    simp only [hz,he,Pi.smul_apply,hf,Jump.move,ht,hs,smul_eq_mul]
    ring

theorem increment_sq (hb : J.Bounded L) (f : Space μ) :
    ‖hb.increment f‖^2 = ∫ z, J.move f z ^ 2 ∂J.law := by
  rw [norm_square]
  exact integral_congr_ae ((hb.increment_ae f).mono fun z hz => congrArg (· ^ 2) hz)

variable [SFinite μ]

def difference (hb : J.Bounded L) : Space μ →L[ℝ] Space J.law :=
  hb.linear.mkContinuous (√(4*L)) fun f => by
    have hL := hb.nonneg
    change ‖hb.increment f‖ ≤ _
    apply le_of_sq_le_sq _ (by positivity)
    rw [hb.increment_sq,mul_pow,Real.sq_sqrt (by positivity)]
    exact hb.move_bound f

theorem difference_ae (hb : J.Bounded L) (f : Space μ) :
    ⇑(hb.difference f) =ᵐ[J.law] J.move f := hb.increment_ae f

end Jump.Bounded
end FengWangKac.Boltzmann
