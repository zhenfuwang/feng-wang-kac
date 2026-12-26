import FengWangKac.SharpPowerTime
import FengWangKac.SharpPowerTest
import FengWangKac.SharpPowerConvergence

/-!
# The power law away from the collision diagonals

We integrate the mollified equation, then remove the regularization
in the balance at every time on the prescribed interval.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

theorem limit_time {T t : ℝ} (ht : t ∈ Icc 0 T)
    {X : ℕ → ℝ → ℝ} {Y : ℝ → ℝ} {b : ℕ → ℝ} {a : ℝ} {B : ℝ → ℝ}
    (hB : IntegrableOn B (Ioc 0 T))
    (hb : Tendsto b atTop (𝓝 a))
    (hi : ∀ᶠ n in atTop, IntervalIntegrable (X n) volume 0 t ∧ (∫ s in (0:ℝ)..t, X n s) = b n)
    (hm : ∀ᶠ n in atTop, ∀ᵐ s ∂volume.restrict (Ioc 0 T), |X n s| ≤ B s)
    (hl : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Tendsto (fun n => X n s) atTop (𝓝 (Y s))) :
    IntervalIntegrable Y volume 0 t ∧ (∫ s in (0:ℝ)..t, Y s) = a := by
  let μ := volume.restrict (Ioc 0 t)
  have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  obtain ⟨m,h⟩ := eventually_atTop.1 (hi.and hm)
  let u := fun n => max n m
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => le_max_left n m) tendsto_id
  have hf (n : ℕ) := h (u n) (le_max_right _ _)
  have hg (n : ℕ) : AEStronglyMeasurable (X (u n)) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hf n).1.1).aestronglyMeasurable
  have hx (n : ℕ) : ∀ᵐ s ∂μ, ‖X (u n) s‖ ≤ B s := by
    simpa only [Real.norm_eq_abs] using ae_restrict_of_ae_restrict_of_subset hs (hf n).2
  have hy : ∀ᵐ s ∂μ, Tendsto (fun n => X (u n) s) atTop (𝓝 (Y s)) :=
    (ae_restrict_of_ae_restrict_of_subset hs hl).mono fun _ h' => h'.comp hu
  have hB : Integrable B μ := hB.mono_set hs
  have hlim := tendsto_integral_of_dominated_convergence _ hg hB hx hy
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  refine ⟨hB.mono' (aestronglyMeasurable_of_tendsto_ae _ hg hy) ?_,
    tendsto_nhds_unique hlim ((hb.comp hu).congr' ?_)⟩
  · filter_upwards [hy,ae_all_iff.mpr hx] with s h₁ h₂
    exact le_of_tendsto' h₁.norm h₂
  · filter_upwards with n
    simpa only [intervalIntegral.integral_of_le ht.1] using (hf n).1.2.symm

variable {N : ℕ} {G F w : ℝ → Configuration N → ℝ}
  {A U : ℝ → Configuration N → Configuration N} {l L T : ℝ}
  {K : Set (Configuration N)} {χ : Configuration N → ℝ} {p v : ℝ → ℝ}

structure Input (F : ℝ → Configuration N → ℝ) (A : ℝ → Configuration N → Configuration N)
    (l L T : ℝ) : Prop where
  lower : 0 < l
  upper : 0 < L
  law : IsWeakKacSolution F
  envelope : ∀ s ∈ Icc 0 T, PowerEnvelope l L (F s)
  score : ∃ B > (0 : ℝ), ∀ᵐ s ∂volume.restrict (Ioc 0 T), HasWeakScore (F s) (A s) ∧
    ∀ i, Integrable (fun V => ‖A s V i‖ ^ 2 * F s V) ∧ (∫ V, ‖A s V i‖ ^ 2 * F s V) ≤ B

def evolution (K : Set (Configuration N)) (χ F G : Configuration N → ℝ)
    (A : Configuration N → Configuration N) (w : Configuration N → ℝ) (p v : ℝ) :=
  -(∫ V, cost (multiplier χ G p) (p - 1) F A V) + forcing K χ F G w p v

theorem local_law (hF : Input F A l L T) (hG : PowerReference G U w T)
    (hp : Path p v T) (hχ : ContDiff ℝ ∞ χ)
    (hK : IsCompact K) (hk : tsupport χ ⊆ K) (hs : ∀ V ∈ K, Function.Injective V)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let Y := fun s => evolution K χ (F s) (G s) (A s) (w s) (p s) (v s)
    IntervalIntegrable Y volume 0 t ∧ (∫ s in (0:ℝ)..t, Y s) =
      spatial K χ (F t) (G t) (p t) - spatial K χ (F 0) (G 0) (p 0) := by
  obtain ⟨D,hD,hkd,hd,hu⟩ := exists_particle_buffer hK hs
  obtain ⟨B,hB,ha⟩ := hF.score
  obtain ⟨R,hR,S,hS,hh⟩ := multiplier_bounds_uniform hG hp hK hχ hk
  obtain ⟨M,hM⟩ := cost_limit (exp_pos (L * N)) hF.lower hF.upper zero_lt_one
    hB hR hS hK hD hkd hd hu
  have hb (s) (h : s ∈ Icc 0 T) : ∀ᵐ V ∂volume,
      1 * exp (-L * energy V) ≤ F s V ∧ F s V ≤ exp (L * N) * exp (-l * energy V) := by
    simpa only [sub_eq_add_neg,← neg_mul,exp_add,one_mul] using (hF.envelope _ h).bounds
  obtain ⟨a,ha',hf⟩ := particleMollify_compact_bounds (exp_pos (L * N))
    hF.lower hF.upper zero_lt_one hK
  obtain ⟨C,hC⟩ := exists_bounds hG hp hK hχ.continuous ha'
    (fun s h => hf _ (hF.law.integrable h.1) (hb s h))
  have he := (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))).and ha
  have hlim := he.mono fun s h => hM _ (p s - 1) (hh s h.1).1 (hh s h.1).2.1
    (hh s h.1).2.2.1 (hh s h.1).2.2.2
    (by have hi := hp.range s (Ioc_subset_Icc_self h.1)
        exact ⟨sub_nonneg.mpr hi.1,by linarith [hi.2]⟩)
    (F s) (A s) (hF.law.integrable h.1.1.le) h.2.1
    (hb s (Ioc_subset_Icc_self h.1)) h.2.2
  have hj (s) (h : s ∈ Icc 0 T) := spatial_limit hG hK hχ.continuous hC h
    (hF.law.integrable h.1) (hF.envelope _ h).pos
  have hi (s) (h : s ∈ Ioc 0 T) := forcing_limit hG hK hχ.continuous hC h
    (hF.law.integrable h.1.le) (hF.envelope _ (Ioc_subset_Icc_self h)).pos
  refine limit_time (X := fun n s => derivative K χ n (F s) (G s) (w s) (p s) (v s))
    (B := fun _ => M + C * volume.real K) ht (integrableOn_const (by simp [Real.volume_Ioc]))
    ((hj t ht).sub (hj 0 (left_mem_Icc.mpr (ht.1.trans ht.2)))) ?_ ?_ ?_
  · filter_upwards [hu] with n hn
    exact mollified hF.law hG hp hχ.continuous ((subset_tsupport _).trans hk) hK hD hd hn hC ht
  · filter_upwards [hu] with n hn
    filter_upwards [hlim,ae_restrict_mem measurableSet_Ioc] with s h hs'
    unfold derivative
    refine (abs_add_le _ _).trans (add_le_add ?_ ((hi _ hs').2.2 n))
    rw [abs_neg]
    exact h.2.2 n hn
  · filter_upwards [hlim,ae_restrict_mem measurableSet_Ioc] with s h hs'
    exact h.2.1.neg.add (hi _ hs').2.1

end FengWangKac.Sharp.PowerLocal
