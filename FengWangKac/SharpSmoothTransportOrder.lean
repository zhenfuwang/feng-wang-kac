import FengWangKac.SharpSmoothTransport

/-!
# Positive combinations and comparisons for the weak transport

A single exceptional set suffices for a continuous family of supporting
lines. We first transfer the rational parameters through the weak equation
and then take their closure separately at each configuration.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp.WeakTransport

variable {N : ℕ} {t : ℝ} {F G H X Y Z : Configuration N → ℝ}

theorem scale (h : WeakTransport t F X) {c : ℝ} (hc : 0 ≤ c) :
    WeakTransport t (fun V => c * F V) (fun V => c * X V) := by
  obtain ⟨a,P,ha,hP,h₀,he⟩ := h.path
  refine ⟨h.input.scale hc,c*a,P,mul_nonneg hc ha,hP,?_,?_⟩
  · filter_upwards [h₀] with V hv
    rw [hv,mul_assoc]
  filter_upwards [he] with V hv
  rw [hv,mul_assoc]

theorem add (h : WeakTransport t F X) (k : WeakTransport t G Y) :
    WeakTransport t (fun V => F V + G V) (fun V => X V + Y V) := by
  obtain ⟨a,P,ha,hP,h₀,he⟩ := h.path
  obtain ⟨b,Q,hb,hQ,k₀,ke⟩ := k.path
  refine ⟨h.input.add k.input,?_⟩
  rcases (add_nonneg ha hb).eq_or_lt with hab | hab
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    refine ⟨0,P,le_rfl,hP,?_,?_⟩
    · filter_upwards [h₀,k₀] with V hv hv'
      simp [hv,hv',ha',hb']
    filter_upwards [he,ke] with V hv hv'
    simp [hv,hv',ha',hb']
  have hm := hP.mix hQ (div_nonneg ha hab.le) (div_nonneg hb hab.le)
    (by rw [← add_div,div_self hab.ne'])
  refine ⟨a+b,_,hab.le,hm,?_,?_⟩
  · filter_upwards [h₀,k₀] with V hv hv'
    rw [hv,hv',mul_add,← mul_assoc,← mul_assoc (a+b),
      mul_div_cancel₀ _ hab.ne',mul_div_cancel₀ _ hab.ne']
  filter_upwards [he,ke] with V hv hv'
  rw [hv,hv',mul_add,← mul_assoc,← mul_assoc (a+b),
    mul_div_cancel₀ _ hab.ne',mul_div_cancel₀ _ hab.ne']

theorem mono (h : WeakTransport t F X) (k : WeakTransport t G Y)
    (hn : 0 < N) (ht : 0 ≤ t) (hle : F ≤ᵐ[volume] G) : X ≤ᵐ[volume] Y := by
  obtain ⟨Z,hZ⟩ := (k.input.sub h.input hle).transport t
  have he := (h.add hZ).unique k hn ht (ae_of_all _ fun V => by ring)
  filter_upwards [he,hZ.nonneg ht] with V hv hv'
  exact (le_add_of_nonneg_right hv').trans_eq hv

private theorem line_iff (a b x y z : ℝ) :
    a*x - b*y ≤ z ↔
      max a 0 * x + max (-b) 0 * y ≤ z + max (-a) 0 * x + max b 0 * y := by
  have he (u : ℝ) : max u 0 - max (-u) 0 = u := by
    rcases le_total u 0 with h | h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  constructor <;> intro h <;> linarith only [h,congrArg (· * x) (he a),congrArg (· * y) (he b)]

theorem support {a b : ℝ → ℝ} (h : WeakTransport t F X) (k : WeakTransport t G Y)
    (m : WeakTransport t H Z) (hn : 0 < N) (ht : 0 ≤ t)
    (ha : Continuous a) (hb : Continuous b)
    (hline : ∀ u, (fun V => a u * F V - b u * G V) ≤ᵐ[volume] H) :
    ∀ᵐ V ∂volume, ∀ u, a u * X V - b u * Y V ≤ Z V := by
  have hq (u : ℚ) : ∀ᵐ V ∂volume, a u * X V - b u * Y V ≤ Z V := by
    have hx := (h.scale (le_max_right (a u) 0)).add (k.scale (le_max_right (-b u) 0))
    have hy := (m.add (h.scale (le_max_right (-a u) 0))).add (k.scale (le_max_right (b u) 0))
    have hw := hx.mono hy hn ht ((hline u).mono fun _ hv => (line_iff _ _ _ _ _).mp hv)
    exact hw.mono fun _ hv => (line_iff _ _ _ _ _).mpr hv
  filter_upwards [ae_all_iff.mpr hq] with V hv u
  refine Rat.denseRange_cast.induction_on u ?_ hv
  exact isClosed_le ((ha.mul continuous_const).sub (hb.mul continuous_const)) continuous_const

end FengWangKac.Sharp.WeakTransport
