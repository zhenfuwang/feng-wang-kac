import FengWangKac.HigherMaximum
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Starting the coupled maximum principle at a positive time

The initial time may depend on the compact support of the upper
observable and on the observation time. Neither enters the constant
in the resulting estimate.
-/

noncomputable section
open Set

namespace FengWangKac.Higher

private theorem scoreOperator_shift (S : DiffusionFrame) (p : Velocity)
    (g : ℝ → Velocity → ℝ) (a t : ℝ) (x : Velocity) :
    scoreOperator S p (fun s => g (a+s)) t x = scoreOperator S p g (a+t) x := by
  unfold scoreOperator
  rw [deriv_comp_const_add (fun s => g s x) a t]

theorem localized_estimate_from_positive {Z V W : ℝ → Velocity → ℝ}
    {T C c D B I : ℝ} (σ : ℝ → Velocity → DiffusionFrame) (p : ℝ → Velocity → Velocity)
    (hC : 0 ≤ C) (hc : 0 < c) (hI : 0 ≤ I)
    (hz : ContinuousOn (Function.uncurry Z) (Ioi 0 ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry V) (Ioi 0 ×ˢ univ))
    (hspace : ∀ t, 0 < t → ContDiff ℝ (1+1) (Z t) ∧ ContDiff ℝ (1+1) (V t))
    (htime : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => Z s v) t ∧
      DifferentiableAt ℝ (fun s => V s v) t)
    (hsupp : ∃ R, ∀ t ∈ Ioc 0 T, ∀ v, R < ‖v‖ → Z t v = 0)
    (hinit : ∃ a ∈ Ioc 0 T, ∀ v, Z a v ≤ I)
    (hb : ∀ t ∈ Ioc 0 T, ∀ v, V t v ∈ Icc 0 B)
    (hle : ∀ t ∈ Ioc 0 T, ∀ v, Z t v ≤ W t v)
    (htop : ∀ t ∈ Ioc 0 T, ∀ v, 0 < Z t v →
      scoreOperator (σ t v) (p t v) Z t v ≤ C * (W t v + 1) / bracket v)
    (hlow : ∀ t ∈ Ioc 0 T, ∀ v,
      scoreOperator (σ t v) (p t v) V t v ≤ (-c * W t v + D) / bracket v)
    (v : Velocity) :
    Z T v ≤ max I (C + (C+1)/c * D) + (C+1)/c * B := by
  obtain ⟨a,ha,hi⟩ := hinit
  obtain ⟨R,hR⟩ := hsupp
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < a+t := add_pos_of_pos_of_nonneg ha.1 ht
  have hin (t : ℝ) (ht : t ∈ Icc 0 (T-a)) : a+t ∈ Ioc 0 T :=
    ⟨hpos t ht.1, by linarith only [ht.2]⟩
  have hm : MapsTo (fun z : ℝ × Velocity => (a+z.1,z.2)) (Ici 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun z hz => ⟨hpos z.1 hz.1,mem_univ _⟩
  have hcont : Continuous (fun z : ℝ × Velocity => (a+z.1,z.2)) := by fun_prop
  suffices Z (a + (T-a)) v ≤ max I (C + (C+1)/c * D) + (C+1)/c * B by
    simpa only [show a + (T-a) = T by ring] using this
  refine localized_estimate (Z := fun t => Z (a+t)) (V := fun t => V (a+t))
    (W := fun t => W (a+t)) (fun t => σ (a+t)) (fun t => p (a+t)) (sub_nonneg.mpr ha.2)
    hC hc hI (hz.comp hcont.continuousOn hm) (hv.comp hcont.continuousOn hm)
    (fun t ht => hspace _ (hpos _ ht.le)) ?_ ⟨R,fun t ht => hR _ (hin t ht)⟩
    (by simpa only [add_zero] using hi) (fun t ht => hb _ (hin t ht))
    (fun t ht => hle _ (hin t ⟨ht.1.le,ht.2⟩)) ?_ ?_ v
  · intro t ht x
    obtain ⟨dz,dv⟩ := htime _ (hpos t ht.le) x
    have hd : DifferentiableAt ℝ (fun s : ℝ => a+s) t := by fun_prop
    exact ⟨dz.comp t hd,dv.comp t hd⟩
  · intro t ht x hx
    rw [scoreOperator_shift]
    exact htop _ (hin t ⟨ht.1.le,ht.2⟩) x hx
  · intro t ht x
    rw [scoreOperator_shift]
    exact hlow _ (hin t ⟨ht.1.le,ht.2⟩) x

end FengWangKac.Higher
