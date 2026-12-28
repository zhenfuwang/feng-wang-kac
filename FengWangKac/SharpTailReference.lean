import FengWangKac.SharpTailProfiles

/-!
# Product references in the localized power identity

Uniform Gaussian bounds control the density above and below on each
compact set. The gradient and logarithmic time derivative grow at most
quadratically in the velocities.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.Sharp

variable {N : ℕ} {l L U H h T M : ℝ} {u w : ℝ → Velocity → ℝ}

private theorem product_bounds (hl : 0 < l) (hL : 0 < L)
    (hg : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hc : ∀ t, 0 ≤ t → Continuous (u t)) (hb : ∀ t, 0 < t → FluxBounds (u t) U H)
    (hw : ∀ t, 0 < t → ∀ v, |w t v| ≤ M * bracket v ^ 2)
    (K : Set (Configuration N)) (hK : IsCompact K) :
    ∃ b > (0 : ℝ), ∃ B > (0 : ℝ),
      (∀ t ∈ Icc 0 T, ∀ V ∈ K, tensorDensity (u t) V ∈ Icc b B) ∧
      (∀ t ∈ Ioc 0 T, ∀ V ∈ K, ‖∑ i, w t (V i)‖ ≤ B ∧
        ∀ i, ‖productScore (u t) V i‖ ≤ B) := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_energy.continuousOn
  let D := envelopeCost l L
  let b := exp (-D * R)
  let B := exp (D * N) + |M * R| + |U * R|
  have hD : 0 < D := zero_lt_one.trans (envelopeCost_gt_one l hL)
  have he (V : Configuration N) : 0 ≤ energy V := (Nat.cast_nonneg N).trans (energy_ge_count V)
  have hr (V) (h : V ∈ K) : energy V ≤ R := (le_abs_self _).trans (hR V h)
  refine ⟨b,exp_pos _,B,by unfold B; positivity,?_,?_⟩
  · intro t ht V h
    have hd := tensor_envelope_bounds hl hL (hg t ht.1) (hc t ht.1) V
    refine ⟨(exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hr V h) (neg_nonpos.mpr hD.le))).trans
      hd.1,hd.2.trans ?_⟩
    refine (exp_le_exp.mpr (sub_le_self _ (mul_nonneg (le_min hl.le zero_le_one) (he V)))).trans ?_
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
  intro t ht V h
  constructor
  · rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => hw t ht.1 (V i)
    rw [← Finset.mul_sum] at h₁
    have h₂ := mul_le_mul (le_abs_self M) (hr V h) (he V) (abs_nonneg M)
    refine (h₁.trans h₂).trans ?_
    unfold B
    linarith only [exp_pos (D * N),abs_nonneg (U * R),show |M| * R ≤ |M*R| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)]
  intro i
  have hu := (hb t ht.1).gradient_nonneg
  have hi : bracket (V i) ≤ R := (le_self_pow₀ (bracket_ge_one _) (by decide : 2 ≠ (0:ℕ))).trans
    ((Finset.single_le_sum (f := fun j => bracket (V j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (hr V h))
  refine ((hb t ht.1).gradient (V i)).trans
    ((mul_le_mul_of_nonneg_left hi hu).trans ((le_abs_self _).trans ?_))
  exact le_add_of_nonneg_left (by positivity)

theorem product_power_reference_positive (hl : 0 < l) (hL : 0 < L)
    (hg : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hc : ∀ t, 0 ≤ t → Continuous (u t)) (hb : ∀ t, 0 < t → FluxBounds (u t) U H)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hs : ∀ t, 0 < t → ContDiff ℝ ∞ (u t))
    (hd : ∀ t, 0 < t → ∀ v, HasDerivAt (fun s => log (u s v)) (w t v) t)
    (hr : ∀ t, 0 < t → Continuous (w t))
    (hw : ∀ t, 0 < t → ∀ v, |w t v| ≤ M * bracket v ^ 2) (T : ℝ) :
    PowerReference (N := N) (fun t => tensorDensity (u t)) (fun t => productScore (u t))
      (fun t V => ∑ i, w t (V i)) T := by
  refine ⟨fun t h => tensorDensity_pos (hg t h.1).pos,?_,?_,?_,?_,?_,?_,
    product_bounds hl hL hg hc hb hw⟩
  · intro t h
    exact continuous_finset_prod _ fun i _ => (hc t h.1).comp (continuous_apply i)
  · intro V
    exact continuousOn_finset_prod _ fun i _ => (ht (V i)).mono Icc_subset_Ici_self
  · intro t h
    exact contDiff_prod (t := Finset.univ)
      (f := fun (j : Fin N) (V : Configuration N) => u t (V j))
      fun j _ => (hs t h.1).comp (contDiff_apply ℝ Velocity j)
  · intro t h i V
    exact particleGradient_tensorDensity ((hs t h.1).differentiable (by simp))
      (hg t h.1.le).pos V i
  · intro t h V
    have he (s) (hs : 0 < s) : exp (∑ i, log (u s (V i))) = tensorDensity (u s) V := by
      rw [← log_prod _ _ (fun i _ => ((hg s hs.le).pos (V i)).ne')]
      exact exp_log (tensorDensity_pos (hg s hs.le).pos V)
    have hh : HasDerivAt (fun r => ∑ i, log (u r (V i))) (∑ i, w t (V i)) t :=
      HasDerivAt.fun_sum fun i _ => hd t h.1 (V i)
    have h' := hh.exp
    rw [he t h.1,mul_comm] at h'
    apply h'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h.1] with s h₁
    exact (he s h₁).symm
  · intro t h
    exact continuous_finset_sum _ fun i _ => (hr t h.1).comp (continuous_apply i)

theorem product_power_reference (hl : 0 < l) (hL : 0 < L)
    (hg : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hc : ∀ t, 0 ≤ t → Continuous (u t)) (hb : ∀ t, 0 ≤ t → FluxBounds (u t) U H)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hs : ∀ t, 0 < t → ContDiff ℝ ∞ (u t))
    (hd : ∀ t, 0 < t → ∀ v, HasDerivAt (fun s => log (u s v)) (w t v) t)
    (hr : ∀ t, 0 < t → Continuous (w t))
    (hw : ∀ t, 0 < t → ∀ v, |w t v| ≤ M * bracket v ^ 2) (T : ℝ) :
    PowerReference (N := N) (fun t => tensorDensity (u t)) (fun t => productScore (u t))
      (fun t V => ∑ i, w t (V i)) T :=
  product_power_reference_positive hl hL hg hc (fun _ ht' => hb _ ht'.le) ht hs hd hr hw T

end FengWangKac.Sharp
