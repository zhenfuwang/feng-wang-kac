import FengWangKac.IteratedIntegral
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Removing the two regularizations from a dissipation comparison

The auxiliary cost may have no limit. Its lower bound on the regularized
entropy drop and its upper bound on a prescribed test are combined
before taking limits. The commutator is removed first, the cutoff second,
and finally the small relative loss in the two estimates.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace FengWangKac.IteratedIntegral

variable {X P : ℕ → ℕ → ℝ → ℝ} {I : ℕ → ℝ}

/-- A uniform-in-time lower bound up to both regularization errors. -/
def Comparison (X P : ℕ → ℕ → ℝ → ℝ) (I : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ m, ∃ E : ℕ → ℝ → ℝ, ∃ B : ℝ,
    (∀ᶠ n in atTop, ∀ s, 0 ≤ s →
      E n s ≤ B ∧ (1 - δ) * P m n s ≤ X m n s + M * I m + E n s) ∧
    ∀ s, 0 ≤ s → Tendsto (fun n => E n s) atTop (𝓝 0)

/-- The approximate lower bound can depend on the time slice. -/
def Tested (P : ℕ → ℕ → ℝ → ℝ) (I : ℕ → ℝ) (s g : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ y < g, ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    y ≤ (1 + δ) * P m n s + M * I m

theorem Comparison.lower_at (h : Comparison X P I) (hi : Tendsto I atTop (𝓝 0))
    {s g : ℝ} (hs : 0 ≤ s) (hg : Tested P I s g) :
    ∀ y < g, ∀ᶠ m in atTop, ∀ᶠ n in atTop, y ≤ X m n s := by
  intro y hy
  obtain ⟨z,hyz,hzg⟩ := exists_between hy
  have ht : Continuous (fun δ : ℝ => (1 - δ) * z - (1 + δ) * y) := by fun_prop
  have ht' : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < (1 - δ) * z - (1 + δ) * y :=
    ht.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa using hyz))
  have hi' : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hj : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨δ,hδ,hpos,hd⟩ := (ht'.and (hi'.and hj)).exists
  obtain ⟨M,hM⟩ := h δ hpos
  obtain ⟨L,hL⟩ := hg δ hpos
  have ht₁ : Tendsto (fun m => ((1-δ)*L+(1+δ)*M) * I m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hi.const_mul ((1-δ)*L+(1+δ)*M)
  filter_upwards [hL z hzg,ht₁.eventually (gt_mem_nhds hδ)] with m hm hm'
  obtain ⟨E,B,he,he'⟩ := hM m
  have ht₂ : Tendsto (fun n => (1 + δ) * E n s) atTop (𝓝 0) := by
    simpa only [mul_zero] using (he' s hs).const_mul (1+δ)
  filter_upwards [hm,he,ht₂.eventually (gt_mem_nhds (sub_pos.mpr hm'))] with n hn hn' hne
  apply le_of_mul_le_mul_left _ (show 0 < 1 + δ by positivity)
  linarith only [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hd.le),
    mul_le_mul_of_nonneg_left (hn' s hs).2 (show 0 ≤ 1 + δ by positivity),hne]

theorem Comparison.integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Comparison X P I) (hi : Tendsto I atTop (𝓝 0))
    (hs : ∀ᵐ s ∂μ, 0 ≤ s)
    {g : ℝ → ℝ} (hg : Integrable g μ)
    (he : ∀ᵐ s ∂μ, Tested P I s (g s))
    {b : ℕ → ℝ} {a : ℝ}
    (hx : ∀ m, ∀ᶠ n in atTop, Integrable (X m n) μ)
    (hl : ∀ m, Tendsto (fun n => ∫ s, X m n s ∂μ) atTop (𝓝 (b m)))
    (hb : Tendsto b atTop (𝓝 a)) :
    (∫ s, g s ∂μ) ≤ a := by
  obtain ⟨M,hM⟩ := h 1 one_pos
  obtain ⟨A,hA⟩ := (hi.const_mul M).bddAbove_range
  refine lower_limit (C := -A-1) hg ?_ hl hb ?_ ?_
  · intro m
    obtain ⟨E,B,hE,_⟩ := hM m
    refine ⟨-M*I m-B,?_⟩
    filter_upwards [hx m,hE] with n hn hn'
    refine ⟨hn,?_⟩
    filter_upwards [hs] with s hs'
    obtain ⟨h₁,h₂⟩ := hn' s hs'
    linarith only [h₁,h₂]
  · intro m
    obtain ⟨E,B,hE,ht⟩ := hM m
    filter_upwards [hs] with s hs'
    have hm : M * I m ≤ A := hA (mem_range_self m)
    filter_upwards [hE,(ht s hs').eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
    linarith only [hm,(hn s hs').2,hn']
  · filter_upwards [hs,he] with s hs' he'
    exact h.lower_at hi hs' he'

end FengWangKac.IteratedIntegral
