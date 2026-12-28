import FengWangKac.ItoMaximal

/-! # Transferring phase balances under fixed-time almost sure equality -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

theorem Process.window_eq [IsFiniteMeasure Q] (hm : Process ℱ M) (hl : Process ℱ L)
    (he : ∀ t, 0 ≤ t → M t =ᵐ[Q] L t) (T : ℝ) :
    Function.uncurry M =ᵐ[window Q 0 T] Function.uncurry L := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm.joint hl.joint)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using he r hr.1.le

theorem Balance.replace_phase [IsFiniteMeasure Q]
    (h : Balance Q ℱ (wave M) (damping M d)) (hm : Process ℱ M) (hl : Process ℱ L)
    (he : ∀ t, 0 ≤ t → M t =ᵐ[Q] L t)
    (hd : ∀ T : ℝ, 0 ≤ T → d =ᵐ[window Q 0 T] e) :
    Balance Q ℱ (wave L) (damping L e) := by
  have hr (T : ℝ) (ht : 0 ≤ T) : damping M d =ᵐ[window Q 0 T] damping L e := by
    filter_upwards [hm.window_eq hl he T,hd T ht] with w hw hx
    change M w.1 w.2 = L w.1 w.2 at hw
    simp only [damping,wave,hw,hx]
  have hb := h.congr_rate hr
  refine ⟨hl.phase,hb.rate,?_⟩
  intro s t hs hst H hh
  have hx (r : ℝ) (hp : 0 ≤ r) : (∫ x, H x * wave L r x ∂Q) = ∫ x, H x * wave M r x ∂Q := by
    apply integral_congr_ae
    filter_upwards [he r hp] with x hx
    rw [wave,wave,hx]
  rw [hx t (hs.trans hst),hx s hs,hb.eq hs hst hh]

end FengWangKac.Ito
