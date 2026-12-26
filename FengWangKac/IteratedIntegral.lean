import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lower bounds under two successive limits

For fixed spatial cutoff, the regularized rates have a common lower
bound. Its size may depend on the cutoff. A second, uniform lower bound
is only required eventually at almost every time. Measurability of the
rates suffices, even if an auxiliary error estimate is not measurable.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace FengWangKac.IteratedIntegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {X : ℕ → α → ℝ} {g : α → ℝ} {a B : ℝ}

/-- The positive part of the deficit has an integrable majorant. -/
theorem lower (hg : Integrable g μ)
    (hi : ∀ᶠ n in atTop, Integrable (X n) μ ∧ ∀ᵐ s ∂μ, B ≤ X n s)
    (hl : Tendsto (fun n => ∫ s, X n s ∂μ) atTop (𝓝 a))
    (he : ∀ᵐ s ∂μ, ∀ᶠ n in atTop, g s ≤ X n s) :
    (∫ s, g s ∂μ) ≤ a := by
  let D := fun n s => max (g s - X n s) 0
  have hd : ∀ᶠ n in atTop, Integrable (D n) μ := hi.mono fun n h =>
    (hg.sub h.1).pos_part
  have ht : Tendsto (fun n => ∫ s, D n s ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun s => |g s| + |B|)
      (hd.mono fun _ h => h.aestronglyMeasurable) ?_ (hg.abs.add (integrable_const _)) ?_
    · filter_upwards [hi] with n hn
      filter_upwards [hn.2] with s hs
      rw [Real.norm_of_nonneg (show 0 ≤ D n s from le_max_right _ _)]
      exact max_le (sub_le_iff_le_add.mpr (by linarith [le_abs_self (g s),neg_le_abs B]))
        (by positivity)
    · filter_upwards [he] with s hs
      exact tendsto_const_nhds.congr' (hs.mono fun n hn => (max_eq_right (sub_nonpos.mpr hn)).symm)
  rw [← add_zero a]
  refine ge_of_tendsto (hl.add ht) ?_
  filter_upwards [hi,hd] with n hn hn'
  rw [← integral_add hn.1 hn']
  exact integral_mono hg (hn.1.add hn') (fun s => by
    simp only [D]
    linarith [le_max_left (g s - X n s) 0])

omit [IsFiniteMeasure μ] in
theorem good_set (hg : Integrable g μ) (hi : ∀ᶠ n in atTop, Integrable (X n) μ) :
    ∃ A : Set α, MeasurableSet A ∧
      ∀ᵐ s ∂μ, s ∈ A ↔ ∀ᶠ n in atTop, g s ≤ X n s := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hi
  let Y := fun n => (hk (max n k) (le_max_right _ _)).aemeasurable.mk (X (max n k))
  let G := hg.aemeasurable.mk g
  have hy (n) : Measurable (Y n) := (hk (max n k) (le_max_right _ _)).aemeasurable.measurable_mk
  have he (n) : X (max n k) =ᵐ[μ] Y n := (hk (max n k) (le_max_right _ _)).aemeasurable.ae_eq_mk
  refine ⟨⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≤ n), {s | G s ≤ Y n s},?_,?_⟩
  · exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_le hg.aemeasurable.measurable_mk (hy n)
  filter_upwards [hg.aemeasurable.ae_eq_mk,ae_all_iff.mpr he] with s hs hs'
  simp only [mem_iUnion,mem_iInter,mem_setOf_eq,← hs',G,← hs,eventually_atTop]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨max m k,fun n hn => ?_⟩
    simpa only [max_eq_left (le_of_max_le_right hn)] using hm n (le_of_max_le_left hn)
  · rintro ⟨m,hm⟩
    exact ⟨m,fun n hn => hm _ (hn.trans (le_max_left _ _))⟩

variable {Z : ℕ → ℕ → α → ℝ} {b : ℕ → ℝ} {C : ℝ}

theorem lower_twice (hg : Integrable g μ)
    (hi : ∀ m, ∃ B : ℝ, ∀ᶠ n in atTop, Integrable (Z m n) μ ∧ ∀ᵐ s ∂μ, B ≤ Z m n s)
    (hl : ∀ m, Tendsto (fun n => ∫ s, Z m n s ∂μ) atTop (𝓝 (b m)))
    (hb : Tendsto b atTop (𝓝 a))
    (hc : ∀ m, ∀ᵐ s ∂μ, ∀ᶠ n in atTop, C ≤ Z m n s)
    (he : ∀ᵐ s ∂μ, ∀ᶠ m in atTop, ∀ᶠ n in atTop, g s ≤ Z m n s) :
    (∫ s, g s ∂μ) ≤ a := by
  classical
  choose B hB using hi
  choose A hA hgood using fun m => good_set hg ((hB m).mono fun _ h => h.1)
  let Y := fun m => (A m).piecewise g (fun _ => C)
  have hy (m) : Integrable (Y m) μ :=
    Integrable.piecewise (hA m) hg.integrableOn (integrable_const _).integrableOn
  have hle (m) : (∫ s, Y m s ∂μ) ≤ b m := by
    refine lower (hy m) (hB m) (hl m) ?_
    filter_upwards [hgood m,hc m] with s hs hs'
    by_cases h : s ∈ A m
    · simpa only [Y,piecewise_eq_of_mem _ _ _ h] using hs.mp h
    · simpa only [Y,piecewise_eq_of_notMem _ _ _ h] using hs'
  refine le_of_tendsto_of_tendsto' ?_ hb hle
  refine tendsto_integral_of_dominated_convergence (fun s => |g s| + |C|)
    (fun m => (hy m).aestronglyMeasurable) (hg.abs.add (integrable_const _)) ?_ ?_
  · intro m
    filter_upwards with s
    simp only [Y,piecewise,Real.norm_eq_abs]
    split <;> simp
  · filter_upwards [he,ae_all_iff.mpr hgood] with s hs hs'
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with m hm
    simp [Y,(hs' m).mpr hm]

theorem lower_limit (hg : Integrable g μ)
    (hi : ∀ m, ∃ B : ℝ, ∀ᶠ n in atTop, Integrable (Z m n) μ ∧ ∀ᵐ s ∂μ, B ≤ Z m n s)
    (hl : ∀ m, Tendsto (fun n => ∫ s, Z m n s ∂μ) atTop (𝓝 (b m)))
    (hb : Tendsto b atTop (𝓝 a))
    (hc : ∀ m, ∀ᵐ s ∂μ, ∀ᶠ n in atTop, C ≤ Z m n s)
    (he : ∀ᵐ s ∂μ, ∀ y < g s, ∀ᶠ m in atTop, ∀ᶠ n in atTop, y ≤ Z m n s) :
    (∫ s, g s ∂μ) ≤ a := by
  have ht : Tendsto (fun ε => ∫ s, g s - ε ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ s, g s ∂μ)) := by
    simp_rw [integral_sub hg (integrable_const _),integral_const,smul_eq_mul]
    have hh : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := ∫ s, g s ∂μ) (f := 𝓝[>] (0:ℝ))).sub
      (hh.const_mul (μ.real univ))
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine lower_twice (hg.sub (integrable_const ε)) hi hl hb hc ?_
  filter_upwards [he] with s hs
  exact hs _ (sub_lt_self _ hε)

end FengWangKac.IteratedIntegral
