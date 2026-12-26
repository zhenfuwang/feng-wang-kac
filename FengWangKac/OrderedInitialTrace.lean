import FengWangKac.OrderedInitialSharp

/-!
# The top trace with a uniform polynomial weight

The initial weight is the density at time zero. On each fixed ball
this is at most twice the density at all sufficiently short times.
The resulting trace constant is independent of the radius.
-/

noncomputable section
open Real Set Metric
open scoped ContDiff InnerProductSpace

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein Ordered

variable {k : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {l L G P A B K c : ℝ}

private theorem local_density (h : IsClassicalLandauSolution u σ)
    (hp : ∀ v, 0 < u 0 v) (R : ℝ) :
    ∃ δ > (0:ℝ), ∀ t, 0 < t → t ≤ δ → ∀ v, ‖v‖ ≤ R → u 0 v ≤ 2*u t v := by
  let W := fun z : ℝ × Velocity => u 0 z.2 - 2 * u (max z.1 0) z.2
  have hc : Continuous W := by
    have hm : Continuous (fun z : ℝ × Velocity => (max z.1 0,z.2)) := by fun_prop
    exact (h.continuous.comp_continuous (continuous_const.prodMk continuous_snd)
      (fun _ => ⟨show (0:ℝ) ≤ 0 from le_rfl,mem_univ _⟩)).sub
        (continuous_const.mul (h.continuous.comp_continuous hm
          (fun z => ⟨le_max_right z.1 (0:ℝ),mem_univ _⟩)))
  have he : ({0} : Set ℝ) ×ˢ closedBall (0 : Velocity) R ⊆ W ⁻¹' Iio 0 := by
    rintro ⟨t,v⟩ ⟨ht,_⟩
    change t = 0 at ht
    simp only [W,mem_preimage,mem_Iio,ht,max_self]
    linarith only [hp v]
  obtain ⟨U,V,hU,_,h₀,hb,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (isOpen_Iio.preimage hc) he
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h₀ (mem_singleton _)))
  refine ⟨r/2, by positivity, ?_⟩
  intro t ht ht' v hv
  have htU : t ∈ U := hrU (by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg ht.le]
    linarith)
  have hvV : v ∈ V := hb (by simpa only [mem_closedBall,dist_zero_right] using hv)
  have hw : W (t,v) < 0 := hUV (show (t,v) ∈ U ×ˢ V from ⟨htU,hvV⟩)
  simpa only [W,max_eq_left ht.le,sub_nonpos] using hw.le

private theorem from_directional {f : Velocity → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : Velocity) (hd : ∀ p : Velocity, ‖p‖ = 1 → ∀ I : Index k,
      |directionalSecond (orderedD I f) v p| ≤ B)
    (I : Index (k+2)) : |orderedD I f v| ≤ B := by
  have hh (i j : Fin 3) (J : Index k) : |orderedD (Fin.cons i (Fin.cons j J)) f v| ≤ B := by
    have hs := orderedD_smooth hf J
    let H := fderiv ℝ (gradient (orderedD J f)) v
    have he (p q : Velocity) : ⟪H p,q⟫_ℝ = D p (D q (orderedD J f)) v := by
      have hg := (smooth_gradient hs).differentiable (by simp) v
      simpa only [gradient_inner] using (D_inner_const hg p q).symm
    have hc (p : Velocity) (hp : ‖p‖ = 1) : |⟪H p,p⟫_ℝ| ≤ B := by
      rw [he,← directionalSecond_D hs]
      exact hd p hp J
    have hl := InitialSharp.unit_column_bound H (hessian_symmetric hs v) hc (basis i) (norm_basis i)
    rw [orderedD_cons,orderedD_cons,← he]
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [norm_basis,mul_one] using hl)
  let e : Fin 3 × Index (k+1) ≃ Index (k+2) := Fin.consEquiv (fun _ => Fin 3)
  let e' : Fin 3 × Index k ≃ Index (k+1) := Fin.consEquiv (fun _ => Fin 3)
  obtain ⟨⟨i,I'⟩,rfl⟩ := e.surjective I
  obtain ⟨⟨j,J⟩,rfl⟩ := e'.surjective I'
  exact hh i j J

def traceBound (k : ℕ) (A : ℝ) := tensorBound (k+2) (36*(count k+1)*A)

theorem Data.trace (d : Data k u σ K c) (hl : 0 < l) (hL : 0 < L) (hG : 0 < G) (hA : 0 < A)
    (hg : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hi : DensityBounds (k+2) A (u 0))
    (hP : 0 < P) (hb : Differential (k+2) P u σ) :
    UpperTrace (k+2) u (traceBound k A) := by
  intro R
  obtain ⟨δ,hδ,hd⟩ := d.directional hl hL hG hA hg hgrad hi hP hb
    (show 0 < max 1 R from zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨r,hr,hu⟩ := local_density d.classical (hg 0 le_rfl).pos R
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro t ht ht' v hv
  have hc := count_pos k
  have hx := (hg t ht.le).pos v
  have hv' := bracket_pos v
  let B := 36*(count k+1)*A
  have hq (I : Index (k+2)) : |orderedD I (u t) v| ≤ B*bracket v^(k+2)*u t v := by
    refine (from_directional (k := k) (smooth_space d.smooth ht) v
      (hd t ht (le_min_iff.mp ht').1 v (hv.trans (le_max_right _ _))) I).trans ?_
    have he := mul_le_mul_of_nonneg_left (hu t ht (le_min_iff.mp ht').2 v hv)
      (by positivity : 0 ≤ 18*(count k+1)*A*bracket v^(k+2))
    unfold B
    linarith only [he]
  rw [scaled,ratio,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _I : Index (k+2), (B*bracket v^(k+2)*u t v)^2 := by
      refine Finset.sum_le_sum fun I _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq I) 2
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,traceBound,tensorBound,
        Nat.mul_comm 2 (k+2),pow_mul,mul_pow,mul_pow]
      unfold B Index
      ring

end FengWangKac.OrderedInitial
