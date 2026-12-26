import FengWangKac.SharpSmoothTransportOrder

/-!
# Signed responses of the Kac evolution

A response to a signed datum is a difference of two nonnegative
responses. Order comparisons, and in particular uniqueness, are
independent of the chosen decomposition.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp

variable {n : ℕ} {t : ℝ} {F G X Y : Configuration n → ℝ}

def Signed (t : ℝ) (F X : Configuration n → ℝ) : Prop :=
  ∃ A B C D, WeakTransport t A B ∧ WeakTransport t C D ∧
    F =ᵐ[volume] (fun V => A V - C V) ∧ X =ᵐ[volume] (fun V => B V - D V)

theorem WeakTransport.signed (h : WeakTransport t F X) : Signed t F X := by
  exact ⟨_,_,_,_,h,h.scale (le_refl 0),by simp,by simp⟩

namespace Signed

theorem congr (h : Signed t F X) (he : F =ᵐ[volume] G) (he' : X =ᵐ[volume] Y) :
    Signed t G Y := by
  obtain ⟨_,_,_,_,ha,hb,hf,hx⟩ := h
  exact ⟨_,_,_,_,ha,hb,he.symm.trans hf,he'.symm.trans hx⟩

theorem integrable (h : Signed t F X) (ht : 0 ≤ t) : Integrable X := by
  obtain ⟨_,_,_,_,ha,hb,_,hx⟩ := h
  exact ((ha.integrable ht).sub (hb.integrable ht)).congr hx.symm

theorem mono (h : Signed t F X) (k : Signed t G Y) (hn : 0 < n) (ht : 0 ≤ t)
    (he : F ≤ᵐ[volume] G) : X ≤ᵐ[volume] Y := by
  obtain ⟨_,_,_,_,ha,hb,hf,hx⟩ := h
  obtain ⟨_,_,_,_,hc,hd,hg,hy⟩ := k
  have hu := (ha.add hd).mono (hc.add hb) hn ht (by
    filter_upwards [hf,hg,he] with V h₁ h₂ h₃
    linarith only [h₁,h₂,h₃])
  filter_upwards [hx,hy,hu] with V h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem neg (h : Signed t F X) :
    Signed t (fun V => -F V) (fun V => -X V) := by
  obtain ⟨_,_,_,_,ha,hb,hf,hx⟩ := h
  refine ⟨_,_,_,_,hb,ha,?_,?_⟩
  · filter_upwards [hf] with V h
    rw [h,neg_sub]
  filter_upwards [hx] with V h
  rw [h,neg_sub]

theorem add (h : Signed t F X) (k : Signed t G Y) :
    Signed t (fun V => F V + G V) (fun V => X V + Y V) := by
  obtain ⟨_,_,_,_,ha,hb,hf,hx⟩ := h
  obtain ⟨_,_,_,_,hc,hd,hg,hy⟩ := k
  refine ⟨_,_,_,_,ha.add hc,hb.add hd,?_,?_⟩
  · filter_upwards [hf,hg] with V h₁ h₂
    rw [h₁,h₂]; ring
  filter_upwards [hx,hy] with V h₁ h₂
  rw [h₁,h₂]; ring

theorem sub (h : Signed t F X) (k : Signed t G Y) :
    Signed t (fun V => F V - G V) (fun V => X V - Y V) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem scale_nonneg (h : Signed t F X) {c : ℝ} (hc : 0 ≤ c) :
    Signed t (fun V => c * F V) (fun V => c * X V) := by
  obtain ⟨_,_,_,_,ha,hb,hf,hx⟩ := h
  refine ⟨_,_,_,_,ha.scale hc,hb.scale hc,?_,?_⟩
  · filter_upwards [hf] with V h
    rw [h,mul_sub]
  filter_upwards [hx] with V h
  rw [h,mul_sub]

theorem scale (h : Signed t F X) (c : ℝ) :
    Signed t (fun V => c * F V) (fun V => c * X V) := by
  rcases le_total 0 c with hc|hc
  · exact h.scale_nonneg hc
  simpa using h.neg.scale_nonneg (neg_nonneg.mpr hc)

theorem bound (h : Signed t F X) (k : Signed t G Y) (hn : 0 < n) (ht : 0 ≤ t)
    (he : ∀ V, |F V| ≤ G V) : ∀ᵐ V ∂volume, |X V| ≤ Y V := by
  have hu := h.mono k hn ht (ae_of_all _ fun V => (le_abs_self _).trans (he V))
  have hv := h.neg.mono k hn ht (ae_of_all _ fun V => (neg_le_abs _).trans (he V))
  filter_upwards [hu,hv] with V h₁ h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

end Signed
end FengWangKac.Sharp
