import FengWangKac.KacReciprocalEstimate
import FengWangKac.KacReciprocalTime
import FengWangKac.KacReciprocalRigidity
import FengWangKac.SmoothParticleIntegrability
import FengWangKac.IteratedComparison

/-!
# Removing the mollifier and the collision cutoff from reciprocal entropy

The iterated integral comparison uses a zero lower test. It passes the
spatial inequality through the time integral without measurability of
the auxiliary commutator errors. The endpoint integrals then converge
by domination by the original density at each of the two times.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace FengWangKac

open SmoothParticle IteratedIntegral

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {ψ : ℝ → ℝ}

theorem localReciprocal_endpoint_limit (hc : ContDiff ℝ ∞ ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    {f : Configuration N → ℝ} (hi : Integrable f) (hp : ∀ᵐ V ∂volume, 0 ≤ f V) :
    Tendsto (fun m => localReciprocal (localEntropyWeight ψ m) f) atTop
      (𝓝 (∫ V, ψ (energy V) * reciprocal (f V))) := by
  have hf := integrable_reciprocal hi hp
  refine tendsto_integral_of_dominated_convergence (fun V => ‖reciprocal (f V)‖)
    ?_ hf.norm ?_ ?_
  · exact fun m => (localEntropyWeight_smooth hc m).continuous.aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · intro m
    filter_upwards with V
    have hr := localEntropyWeight_range hb m V
    rw [norm_mul, Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  · filter_upwards [localEntropyWeight_ae_eq ψ] with V hv
    apply tendsto_const_nhds.congr'
    filter_upwards [hv] with m hm
    rw [hm]

/-- The spatial estimate at probability densities implies contraction
for every weak solution, including intervals starting at time zero. -/
theorem reciprocal_contraction_of_estimate (hn : 0 < N) (h : ReciprocalEstimate N)
    (hF : IsWeakKacSolution F) : ReciprocalContraction F := by
  intro ψ hc hk hb r t hr hrt
  let X := fun m n s => roundReciprocalRate (localEntropyWeight ψ m) n (F s)
  let I := fun m => ∫ V : Configuration N, cutoffEnergy ψ (diagonalCutoff m) V
  let b := fun m => (localReciprocal (localEntropyWeight ψ m) (F r) -
    localReciprocal (localEntropyWeight ψ m) (F t)) / N
  have hcomp : Comparison X (fun _ _ _ => 0) I := by
    intro δ _
    refine ⟨1, fun m => ?_⟩
    obtain ⟨B,_,E,hE,hlim⟩ := h ψ hc hk hb m
    refine ⟨fun n s => E n (F s), B, ?_, fun s hs =>
      hlim _ (hF.integrable hs) (hF.nonneg s hs) (hF.mass s hs)⟩
    filter_upwards [hE] with n hn' s hs
    obtain ⟨he,hg⟩ := hn' _ (hF.integrable hs) (hF.nonneg s hs) (hF.mass s hs)
    rw [mul_zero, one_mul]
    exact ⟨he.2,hg⟩
  have hlim (m : ℕ) := hF.roundReciprocal_time (localEntropyWeight_smooth hc m)
    (localEntropyWeight_compact hk m) (localEntropyWeight_distinct ψ m) hr hrt
  have hend (s : ℝ) (hs : 0 ≤ s) :=
    localReciprocal_endpoint_limit hc hb (hF.integrable hs) (hF.nonneg s hs)
  have htest : ∀ᵐ s ∂volume.restrict (Ioc r t), Tested (fun _ _ _ => 0) I s 0 := by
    filter_upwards with s δ _
    refine ⟨0, fun y hy => ?_⟩
    filter_upwards with m
    filter_upwards with n
    simpa only [mul_zero, zero_mul, add_zero] using hy.le
  have htime : ∀ᵐ s ∂volume.restrict (Ioc r t), 0 ≤ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hr.trans_lt hs.1).le
  have hj : ∀ m, ∀ᶠ n in atTop, Integrable (X m n) (volume.restrict (Ioc r t)) :=
    fun m => (hlim m).1.mono fun n h' =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mp h'.1
  have hl : ∀ m, Tendsto (fun n => ∫ s in Ioc r t, X m n s) atTop (𝓝 (b m)) := by
    intro m
    simpa only [X, b, intervalIntegral.integral_of_le hrt] using (hlim m).2
  have hle := hcomp.integral (cutoffEnergy_limit hk) htime (g := fun _ => 0)
    (integrable_const _) htest hj hl (((hend r hr).sub (hend t (hr.trans hrt))).div_const (N:ℝ))
  rw [integral_zero, le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < N), zero_mul, sub_nonneg] at hle
  exact hle

end FengWangKac
