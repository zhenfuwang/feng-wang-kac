import FengWangKac.SharpPowerProduction

/-!
# Scalar power derivative and compact bounds

The partial derivative in the particle density equals the multiplier
used to test the mollified equation. The other two derivatives enter
as explicit source terms, including the logarithm of the density ratio.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

def moment (r x y p : ℝ) := r * (y * (x / y) ^ p)

def source (r x y p v w : ℝ) :=
  moment r x y p * (v * log (x / y) - (p - 1) * w)

def coefficient (r x y p : ℝ) := r * p * y ^ (1 - p) * x ^ (p - 1)

theorem coefficient_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r p : ℝ) :
    coefficient r x y p = moment r x y p * p / x := by
  unfold coefficient moment
  rw [rpow_sub hy _ _, rpow_one, rpow_sub_one hx.ne', div_rpow hx.le hy.le]
  ring

theorem moment_deriv {x y p : ℝ → ℝ} {s d w v : ℝ} (r : ℝ)
    (hx : 0 < x s) (hy : 0 < y s) (hd : HasDerivAt x d s)
    (hw : HasDerivAt y (w * y s) s) (hv : HasDerivAt p v s) :
    HasDerivAt (fun u => moment r (x u) (y u) (p u))
      (coefficient r (x s) (y s) (p s) * d + source r (x s) (y s) (p s) v w) s := by
  have hz := div_pos hx hy
  have h := (hw.mul ((hd.div hw hy.ne').rpow hv hz)).const_mul r
  rw [coefficient_eq hx hy]
  unfold source moment
  convert h using 1
  simp only [Pi.div_apply, rpow_sub_one hz.ne']
  field_simp
  ring

section Continuity
variable {X : Type*} [TopologicalSpace X] {s : Set X} {r x y p v w : X → ℝ}

theorem moment_cont (hr : ContinuousOn r s) (hx : ContinuousOn x s)
    (hy : ContinuousOn y s) (hp : ContinuousOn p s)
    (hx' : ∀ a ∈ s, 0 < x a) (hy' : ∀ a ∈ s, 0 < y a) :
    ContinuousOn (fun a => moment (r a) (x a) (y a) (p a)) s :=
  hr.mul (hy.mul ((hx.div hy fun a ha => (hy' a ha).ne').rpow hp
    fun a ha => Or.inl (div_pos (hx' a ha) (hy' a ha)).ne'))

theorem source_cont (hr : ContinuousOn r s) (hx : ContinuousOn x s)
    (hy : ContinuousOn y s) (hp : ContinuousOn p s)
    (hv : ContinuousOn v s) (hw : ContinuousOn w s)
    (hx' : ∀ a ∈ s, 0 < x a) (hy' : ∀ a ∈ s, 0 < y a) :
    ContinuousOn (fun a => source (r a) (x a) (y a) (p a) (v a) (w a)) s :=
  (moment_cont hr hx hy hp hx' hy').mul
    ((hv.mul ((hx.div hy fun a ha => (hy' a ha).ne').log
      fun a ha => (div_pos (hx' a ha) (hy' a ha)).ne')).sub
      ((hp.sub continuousOn_const).mul hw))

theorem coefficient_cont (hr : ContinuousOn r s) (hx : ContinuousOn x s)
    (hy : ContinuousOn y s) (hp : ContinuousOn p s)
    (hx' : ∀ a ∈ s, 0 < x a) (hy' : ∀ a ∈ s, 0 < y a) :
    ContinuousOn (fun a => coefficient (r a) (x a) (y a) (p a)) s :=
  ((hr.mul hp).mul (hy.rpow (continuousOn_const.sub hp)
    fun a ha => Or.inl (hy' a ha).ne')).mul
    (hx.rpow (hp.sub continuousOn_const) fun a ha => Or.inl (hx' a ha).ne')

end Continuity

theorem compact_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B R D W : ℝ) :
    ∃ M > (0 : ℝ), ∀ r x y p v w, ‖r‖ ≤ R → x ∈ Icc a A → y ∈ Icc b B →
      p ∈ Icc 1 2 → ‖v‖ ≤ D → ‖w‖ ≤ W →
      ‖moment r x y p‖ ≤ M ∧ ‖coefficient r x y p‖ ≤ M ∧ ‖source r x y p v w‖ ≤ M := by
  let K := Icc (-R) R ×ˢ Icc a A ×ˢ Icc b B ×ˢ Icc (1:ℝ) 2 ×ˢ Icc (-D) D ×ˢ Icc (-W) W
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  have hx : ∀ a ∈ K, 0 < a.2.1 := fun _ h => ha.trans_le h.2.1.1
  have hy : ∀ a ∈ K, 0 < a.2.2.1 := fun _ h => hb.trans_le h.2.2.1.1
  have hr := (continuous_fst (X := ℝ) (Y := ℝ × ℝ × ℝ × ℝ × ℝ)).continuousOn (s := K)
  have h := continuous_snd.continuousOn (s := K)
  have h₁ := moment_cont hr h.fst h.snd.fst h.snd.snd.fst hx hy
  have h₂ := coefficient_cont hr h.fst h.snd.fst h.snd.snd.fst hx hy
  have h₃ := source_cont hr h.fst h.snd.fst h.snd.snd.fst
    h.snd.snd.snd.fst h.snd.snd.snd.snd hx hy
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ((h₁.prodMk h₂).prodMk h₃)
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro r x y p v w hR hX hY hP hD hW
  have h' := (hC (r,x,y,p,v,w) ⟨abs_le.mp hR,hX,hY,hP,abs_le.mp hD,abs_le.mp hW⟩).trans
    (le_max_left _ (1 : ℝ))
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at h'
  exact ⟨h'.1.1,h'.1.2,h'.2⟩

end FengWangKac.Sharp.PowerLocal
