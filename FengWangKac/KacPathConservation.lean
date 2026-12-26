import FengWangKac.KacPathBasic
import FengWangKac.KacMomentumEnergy
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Simultaneous conservation along continuous Kac paths

For a bounded smooth invariant test, the initial-test identity determines
both its second moment and its correlation with its initial value. The
mean square of the increment is therefore zero. Compact truncations of
each component recover the unbounded joint invariant without moment
assumptions. A single null set suffices for all nonnegative times by
continuity of the paths.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace FengWangKac.KacPathIdentity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {N : ℕ} {X : ℝ → Ω → Configuration N}
  {L : (Configuration N → ℝ) → Configuration N → ℝ}

/-- At a fixed time, testing against the initial value and testing the
square against one shows that the observable has zero displacement. -/
theorem ae_constant_test (h : KacPathIdentity μ X L)
    {φ : Configuration N → ℝ} (hs : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (h₁ : ∀ V, L φ V = 0) (h₂ : ∀ V, L (φ * φ) V = 0) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ x ∂μ, φ (X t x) = φ (X 0 x) := by
  let Y (s : ℝ) (x : Ω) := φ (X s x)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hs.continuous
  have hm (s) (hh : 0 ≤ s) : AEStronglyMeasurable (Y s) μ :=
    (hs.continuous.measurable.comp_aemeasurable (h.measurable s hh)).aestronglyMeasurable
  have hi (s) (hh : 0 ≤ s) : Integrable (Y s) μ :=
    (integrable_const C).mono' (hm s hh) (ae_of_all _ fun _ => hC _)
  have hp (s r) (hh : 0 ≤ s) (hr : 0 ≤ r) :
      Integrable (fun x => Y s x * Y r x) μ :=
    (hi r hr).bdd_mul (hm s hh) ⟨C,fun _ => hC _⟩
  have hc : (∫ x, Y t x * Y 0 x ∂μ) = ∫ x, Y 0 x * Y 0 x ∂μ := by
    have hb : ∃ A, ∀ V, |φ V| ≤ A := ⟨C,fun V => by rw [← Real.norm_eq_abs]; exact hC V⟩
    simpa only [h₁,zero_mul,integral_zero,intervalIntegral.integral_zero,add_zero] using
      (h.weak φ hs hk φ hs.continuous hb t ht).2.2
  have hd : (∫ x, Y t x * Y t x ∂μ) = ∫ x, Y 0 x * Y 0 x ∂μ := by
    have hb : ∃ A : ℝ, ∀ _ : Configuration N, |(1:ℝ)| ≤ A := ⟨1,by simp⟩
    simpa only [h₂,zero_mul,mul_one,integral_zero,intervalIntegral.integral_zero,add_zero,
      Pi.mul_apply] using
      (h.weak (φ*φ) (hs.mul hs) hk.mul_right (fun _ => 1) continuous_const hb t ht).2.2
  have he : (fun x => (Y t x - Y 0 x) ^ 2) =
      fun x => Y t x * Y t x - 2 * (Y t x * Y 0 x) + Y 0 x * Y 0 x := by
    funext x
    ring
  have ii := (hp t t ht ht).sub' ((hp t 0 ht le_rfl).const_mul 2)
  have hj : Integrable (fun x => (Y t x - Y 0 x) ^ 2) μ := by
    rw [he]
    exact ii.add (hp 0 0 le_rfl le_rfl)
  have hz : (∫ x, (Y t x - Y 0 x) ^ 2 ∂μ) = 0 := by
    rw [he,integral_add ii (hp 0 0 le_rfl le_rfl),integral_sub (hp t t ht ht)
      ((hp t 0 ht le_rfl).const_mul 2),integral_const_mul,hc,hd]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hj).mp hz] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

private def cutoff (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(n:ℝ)+1,(n:ℝ)+2,by positivity,by linarith⟩

private theorem cutoff_one (n : ℕ) {r : ℝ} (hr : ‖r‖ ≤ n) : cutoff n r = 1 := by
  apply (cutoff n).one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hr.trans (le_add_of_nonneg_right zero_le_one)

variable (h : KacPathIdentity μ X L)
  (hinv : ∀ ψ : Velocity × ℝ → ℝ, ContDiff ℝ ∞ ψ →
    ∀ V : Configuration N, L (ψ ∘ momentumEnergy) V = 0)

include h hinv in
theorem ae_invariant_test {ψ : Velocity × ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ x ∂μ, ψ (momentumEnergy (X t x)) = ψ (momentumEnergy (X 0 x)) := by
  let φ (n : ℕ) (z : Velocity × ℝ) := cutoff n (N + z.2) * ψ z
  have hc (n) : ContDiff ℝ ∞ (φ n) :=
    ((cutoff n).contDiff.comp (contDiff_const.add contDiff_snd)).mul hs
  have he (n) (V : Configuration N) :
      φ n (momentumEnergy V) = cutoff n (energy V) * ψ (momentumEnergy V) := by
    rw [energy_eq_momentumEnergy]
  have hk (n) : HasCompactSupport (φ n ∘ momentumEnergy (N := N)) := by
    rw [show (φ n ∘ momentumEnergy (N := N)) =
      ((cutoff n) ∘ energy) * (ψ ∘ momentumEnergy) from funext (he n)]
    exact (hasCompactSupport_comp_energy (cutoff n).hasCompactSupport).mul_right
  have hn (n) := h.ae_constant_test ((hc n).comp contDiff_momentumEnergy) (hk n)
    (hinv _ (hc n)) (hinv _ ((hc n).mul (hc n))) t ht
  filter_upwards [ae_all_iff.mpr hn] with x hx
  obtain ⟨n,hn⟩ := exists_nat_ge (max ‖energy (X t x)‖ ‖energy (X 0 x)‖)
  have hz := hx n
  rw [Function.comp_apply,Function.comp_apply,he,he,
    cutoff_one n (max_le_iff.mp hn).1,cutoff_one n (max_le_iff.mp hn).2,one_mul,one_mul] at hz
  exact hz

include h hinv in
theorem ae_momentumEnergy_at (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ x ∂μ, momentumEnergy (X t x) = momentumEnergy (X 0 x) := by
  have hp (i : Fin 3) := h.ae_invariant_test hinv
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst) t ht
  have he := h.ae_invariant_test hinv (ψ := Prod.snd) contDiff_snd t ht
  filter_upwards [ae_all_iff.mpr hp,he] with x hx hy
  refine Prod.ext ?_ hy
  ext i
  exact hx i

include h hinv in
/-- Pointwise conservation of the two invariants on a single event of
full measure, for every nonnegative time. -/
theorem ae_momentumEnergy_of_invariant
    (hc : ∀ᵐ x ∂μ, ContinuousOn (fun t => X t x) (Ici 0)) :
    ∀ᵐ x ∂μ, ∀ t, 0 ≤ t → momentumEnergy (X t x) = momentumEnergy (X 0 x) := by
  have hq (q : ℚ) := h.ae_momentumEnergy_at hinv (max (q:ℝ) 0) (le_max_right _ _)
  filter_upwards [ae_all_iff.mpr hq,hc] with x hx hx' t ht
  have hd : Continuous (fun s : ℝ => momentumEnergy (X (max s 0) x)) :=
    contDiff_momentumEnergy.continuous.comp
      (hx'.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s (0:ℝ)))
  have he : ∀ s : ℝ, momentumEnergy (X (max s 0) x) = momentumEnergy (X 0 x) :=
    fun s => Rat.denseRange_cast.induction_on s (isClosed_eq hd continuous_const) hx
  simpa only [max_eq_left ht] using he t

theorem ae_momentumEnergy (hw : KacPathIdentity μ X kacGenerator)
    (hc : ∀ᵐ x ∂μ, ContinuousOn (fun t => X t x) (Ici 0)) :
    ∀ᵐ x ∂μ, ∀ t, 0 ≤ t → momentumEnergy (X t x) = momentumEnergy (X 0 x) :=
  hw.ae_momentumEnergy_of_invariant
    (fun _ hψ => kacGenerator_comp_momentumEnergy (hψ.differentiable (by simp))) hc

end FengWangKac.KacPathIdentity
