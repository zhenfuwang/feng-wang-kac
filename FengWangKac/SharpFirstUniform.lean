import FengWangKac.SharpFirstSpatial
import FengWangKac.SharpFirstFamily
import FengWangKac.OrderedInitialNorm

/-! # Time-uniform bounds for compact families of velocity tests -/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.First
open Higher HigherBernstein Bernstein

variable {ψ : ℝ → Velocity → ℝ} {K : Set Velocity} {T : ℝ}

theorem Spatial.gradient_cont (h : Spatial 2 ψ) (v : Velocity) :
    ContinuousOn (fun t => gradient (ψ t) v) (Ici 0) := by
  have he : (fun t => gradient (ψ t) v) = fun t =>
      ∑ i, partialD [i] (ψ t) v • basis i := by
    funext t
    simp only [cons,nil,← gradient_inner,OrderedInitial.expansion]
  rw [he]
  refine continuousOn_finset_sum _ fun i _ => ContinuousOn.smul ?_ continuousOn_const
  exact (h.cont [i] (by simp)).comp (continuous_id.prodMk
    (continuous_const (y := v))).continuousOn fun _ ht => ⟨ht,mem_univ _⟩

theorem Spatial.partial_bound (h : Spatial 2 ψ) (hK : IsCompact K)
    (hs : ∀ t, 0 ≤ t → Function.support (ψ t) ⊆ K) (T : ℝ)
    (I : Word) (hi : I.length ≤ 2) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ v, |partialD I (ψ t) v| ≤ B := by
  have hc := (h.cont I hi).mono
    (show (Icc 0 T ×ˢ K) ⊆ (Ici 0 ×ˢ univ) from fun _ hx => ⟨hx.1.1,mem_univ _⟩)
  obtain ⟨B,hb⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine ⟨|B|,fun t ht v => ?_⟩
  by_cases hv : v ∈ K
  · rw [← Real.norm_eq_abs]
    exact (hb (t,v) ⟨ht,hv⟩).trans (le_abs_self B)
  have hz : v ∉ tsupport (partialD I (ψ t)) := by
    clear hi hc hb
    induction I with
    | nil => exact fun hx => hv (closure_minimal (hs t ht.1) hK.isClosed hx)
    | cons i I ih =>
      intro hu
      apply ih
      apply tsupport_fderiv_subset (𝕜 := ℝ)
      apply closure_mono _ hu
      exact fun x hx hx' => hx (by rw [cons,D,show fderiv ℝ (partialD I (ψ t)) x = 0 from hx']; rfl)
  rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]
  exact abs_nonneg _

theorem Spatial.family (h : Spatial 2 ψ) (hK : IsCompact K)
    (hs : ∀ t, 0 ≤ t → Function.support (ψ t) ⊆ K) (T : ℝ) :
    TestFamily ψ T := by
  refine ⟨fun _ ht => h.smooth _ ht.1.le,
    fun _ ht => HasCompactSupport.of_support_subset_isCompact hK (hs _ ht.1.le),?_,
    fun v => (h.gradient_cont v).mono (fun _ ht => ht.1.le)⟩
  choose B hB using fun i => h.partial_bound hK hs T [i] (by simp)
  choose C hC using fun p : Fin 3 × Fin 3 => h.partial_bound hK hs T [p.1,p.2] (by simp)
  obtain ⟨b,hb⟩ := (finite_range B).bddAbove
  obtain ⟨c,hc⟩ := (finite_range C).bddAbove
  refine ⟨3*|b|,9*|c|,fun t ht => ?_⟩
  have hd := (smooth_gradient (h.smooth t ht.1.le)).differentiable (by simp)
  refine ⟨by positivity,by positivity,by rw [weight_gradient]; exact hd,?_,?_⟩
  · intro v
    rw [weight_gradient]
    refine (OrderedInitial.coordinate_bound (K := |b|) (p := gradient (ψ t) v) ?_).trans
      (le_mul_of_one_le_right (by positivity) (bracket_ge_one v))
    intro i
    rw [gradient_inner]
    exact (hB i t (Ioc_subset_Icc_self ht) v).trans ((hb (mem_range_self i)).trans (le_abs_self b))
  · intro v
    rw [logHessian,weight_gradient]
    refine (OrderedInitial.hessian_bound (K := |c|) hd v ?_).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (bracket_ge_one v)))
    intro i j
    exact (hC (i,j) t (Ioc_subset_Icc_self ht) v).trans
      ((hc (mem_range_self (i,j))).trans (le_abs_self c))

end FengWangKac.Sharp.First
