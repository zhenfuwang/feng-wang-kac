import FengWangKac.BoltzmannAngularTriangle

/-! # Absorption of an angular path integral by a quadratic increment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

variable {F G : ℝ → ℝ} {δ k : ℝ}

theorem arc_young (hδ : 0 < δ) {u v w y : ℝ}
    (hu : 0 ≤ u) (hv : u^2 ≤ v) (hy : y ≤ k*w) :
    y*u ≤ δ*v + k^2/δ*w^2 := by
  refine (mul_le_mul_of_nonneg_right hy hu).trans ?_
  have h := sq_nonneg (δ*u-k*w)
  have ht : 0 ≤ δ^2*v+k^2*w^2 := by
    have := (sq_nonneg u).trans hv
    positivity
  apply le_of_mul_le_mul_left _ hδ
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg δ)]

namespace PowerAngles

theorem weighted_integral (h : PowerAngles b β ν θ c C) (hε : 0 < ε)
    (hG : IntegrableOn G (Ioc 0 θ) (regularAngles b ν θ ε)) :
    IntegrableOn (fun s => grazingDensity β ν θ ε s * G s) (Ioc 0 θ) ∧
    (∫ s in Ioc 0 θ, grazingDensity β ν θ ε s * G s) =
      ∫ s in Ioc 0 θ, G s ∂regularAngles b ν θ ε := by
  have hm := (h.density_measurable ε).ennreal_ofReal
  have hf : ∀ᵐ s ∂volume.restrict (Ioc 0 θ),
      ENNReal.ofReal (grazingDensity β ν θ ε s) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun s => (ENNReal.ofReal (grazingDensity β ν θ ε s)).toReal • G s)
      =ᵐ[volume.restrict (Ioc 0 θ)] (fun s => grazingDensity β ν θ ε s * G s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [ENNReal.toReal_ofReal (h.density_pos hε hs).le,smul_eq_mul]
  rw [IntegrableOn,h.regular_restrict hε,integrable_withDensity_iff_integrable_smul' hm hf] at hG
  exact ⟨hG.congr he,by rw [h.regular_restrict hε,
    integral_withDensity_eq_integral_toReal_smul hm hf,integral_congr_ae he]⟩

theorem arc_bound (h : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hδ : 0 < δ) (hk : 0 ≤ k) (hF : IntegrableOn F (Ioc 0 θ))
    (hG : IntegrableOn G (Ioc 0 θ) (regularAngles b ν θ ε))
    (hp : ∀ s ∈ Ioc 0 θ, 0 ≤ F s) (hb : ∀ s ∈ Ioc 0 θ, F s ^ 2 ≤ G s) :
    k * (∫ t in Ioc 0 θ, arcIntegral F t ∂regularAngles b ν θ ε) ≤
      δ * (∫ s in Ioc 0 θ, G s ∂regularAngles b ν θ ε) +
        k^2/δ * ratioCost ν θ c C := by
  haveI := h.finite hε.1
  obtain ⟨_,hi,he⟩ := angular_triangle (regularAngles b ν θ ε) θ hF
  obtain ⟨hj,hm⟩ := h.weighted_integral hε.1 hG
  have hd := (h.tail_square hε).scale (show 0 ≤ k^2/δ by positivity)
  rw [he,← integral_const_mul,← hm,← integral_const_mul]
  refine le_trans ?_ (add_le_add le_rfl hd.le)
  rw [← integral_add (hj.const_mul δ) hd.integrable]
  refine integral_mono_ae (hi.const_mul k) ((hj.const_mul δ).add hd.integrable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  let w := C / (ν*c) * (s+ε)
  have ht := mul_le_mul_of_nonneg_left (h.tail_mass hε.1 hs) hk
  rw [weightedTail,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ht (hp s hs)).trans ?_
  have hu := arc_young hδ (hp s hs) (hb s hs) (le_refl (k*w))
  refine le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_right hu (h.density_pos hε.1 hs).le) ?_)
  · exact le_of_eq (by unfold w; ring)
  exact le_of_eq (by unfold w; ring)

end PowerAngles

end FengWangKac.Boltzmann
