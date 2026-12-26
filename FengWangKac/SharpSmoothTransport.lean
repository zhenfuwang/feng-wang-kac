import FengWangKac.SharpSmoothTransportInput
import FengWangKac.KacWeakUniqueness
import FengWangKac.Equilibrium

/-!
# Transport of nonnegative densities with a radial upper bound

We work with trajectories of the original weak master equation. The
construction of a positive propagator on every L¹ datum is unnecessary.
Existence for ordered differences and uniqueness against the bounded
representative give the needed comparison.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {t : ℝ} {F G X Y : Configuration N → ℝ}

structure WeakTransport (t : ℝ) (F X : Configuration N → ℝ) : Prop where
  input : RadialInput F
  path : ∃ (a : ℝ) (P : ℝ → Configuration N → ℝ), 0 ≤ a ∧ IsWeakKacSolution P ∧
    (F =ᵐ[volume] fun V => a * P 0 V) ∧ (X =ᵐ[volume] fun V => a * P t V)

theorem RadialInput.transport (h : RadialInput F) (t : ℝ) : ∃ X, WeakTransport t F X := by
  rcases (integral_nonneg_of_ae h.nonneg).eq_or_lt with hm | hm
  · have hz := (integral_eq_zero_iff_of_nonneg_ae h.nonneg h.integrable).mp hm.symm
    refine ⟨0,h,0,_,le_rfl,maxwellian_stationary,?_,?_⟩
    · simpa using hz
    exact ae_of_all _ fun V => (zero_mul _).symm
  obtain ⟨P,hP,_,he⟩ := h.realize hm rfl
  exact ⟨_,h,_,P,hm.le,hP,Filter.EventuallyEq.of_eq he,Filter.EventuallyEq.rfl⟩

namespace WeakTransport

theorem of_solution {P : ℝ → Configuration N → ℝ} (h : IsWeakKacSolution P)
    (hF : RadialInput F) (h₀ : P 0 =ᵐ[volume] F) (t : ℝ) : WeakTransport t F (P t) := by
  exact ⟨hF,1,P,zero_le_one,h,by simpa using h₀.symm,by simp⟩

theorem nonneg (h : WeakTransport t F X) (ht : 0 ≤ t) : ∀ᵐ V ∂volume, 0 ≤ X V := by
  obtain ⟨a,P,ha,hP,_,he⟩ := h.path
  filter_upwards [he,hP.nonneg t ht] with V hv hv'
  exact (mul_nonneg ha hv').trans_eq hv.symm

theorem integrable (h : WeakTransport t F X) (ht : 0 ≤ t) : Integrable X := by
  obtain ⟨a,P,_,hP,_,he⟩ := h.path
  exact ((hP.integrable ht).const_mul a).congr he.symm

theorem mass (h : WeakTransport t F X) (ht : 0 ≤ t) : (∫ V, X V) = ∫ V, F V := by
  obtain ⟨a,P,_,hP,h₀,he⟩ := h.path
  rw [integral_congr_ae he,integral_congr_ae h₀,integral_const_mul,integral_const_mul,
    hP.mass _ ht,hP.mass _ le_rfl]

theorem unique (h : WeakTransport t F X) (k : WeakTransport t G Y) (hn : 0 < N)
    (ht : 0 ≤ t) (hfg : F =ᵐ[volume] G) : X =ᵐ[volume] Y := by
  obtain ⟨a,P,ha,hP,h₀,hX⟩ := h.path
  obtain ⟨b,Q,_,hQ,k₀,hY⟩ := k.path
  have hm : (∫ V, F V) = a := by
    rw [integral_congr_ae h₀,integral_const_mul,hP.mass _ le_rfl,mul_one]
  have hm' : (∫ V, F V) = b := by
    rw [integral_congr_ae (hfg.trans k₀),integral_const_mul,hQ.mass _ le_rfl,mul_one]
  have hab := hm.symm.trans hm'
  clear hm'
  subst b
  rcases ha.eq_or_lt with rfl | ha
  · filter_upwards [hX,hY] with V hv hv'
    rw [hv,hv',zero_mul,zero_mul]
  obtain ⟨R,hR,hb,hr⟩ := h.input.realize ha hm
  have hpr : P 0 =ᵐ[volume] R 0 := by
    filter_upwards [h₀] with V hv
    rw [hr] at hv
    exact mul_left_cancel₀ ha.ne' hv.symm
  have hqr : Q 0 =ᵐ[volume] R 0 := by
    filter_upwards [hfg.trans k₀] with V hv
    rw [hr] at hv
    exact mul_left_cancel₀ ha.ne' hv.symm
  have hu := @unique_of_reciprocal_contraction N P R (fun _ hw => hw.reciprocal_contraction hn)
    hP hR hb hpr t ht
  have hv := @unique_of_reciprocal_contraction N Q R (fun _ hw => hw.reciprocal_contraction hn)
    hQ hR hb hqr t ht
  filter_upwards [hX,hY,hu,hv] with V hx hy hp hq
  rw [hx,hy,hp,hq]

end WeakTransport
end FengWangKac.Sharp
