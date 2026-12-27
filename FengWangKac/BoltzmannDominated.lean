import FengWangKac.BoltzmannL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dominated convergence for observables of strongly converging densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}


variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {X : ι → Space μ}
  {x y : Space μ} {B : α → ℝ}

theorem dominated_l2 (hx : Tendsto X l (𝓝 x)) {F : ι → α → ℝ} {f : α → ℝ}
    (hi : Integrable B μ) (hm : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ)
    (hb : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖F i a‖ ≤ B a)
    (hc : ∀ s : ℕ → ι, Tendsto s atTop l → ∀ᵐ a ∂μ,
      Tendsto (fun n => X (s n) a) atTop (𝓝 (x a)) →
      Tendsto (fun n => F (s n) a) atTop (𝓝 (f a))) :
    Tendsto (fun i => ∫ a, F i a ∂μ) l (𝓝 (∫ a, f a ∂μ)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,hms,ha⟩ := (tendstoInMeasure_of_tendsto_Lp (hx.comp hns)).exists_seq_tendsto_ae
  have hs := hns.comp hms.tendsto_atTop
  refine ⟨ms,tendsto_integral_filter_of_dominated_convergence (f := f)
    (F := fun n => F (ns (ms n))) B (hs.eventually hm) (hs.eventually hb) hi ?_⟩
  filter_upwards [ha,hc _ hs] with a h₁ h₂
  exact h₂ h₁

theorem dominated_l1 (hx : Tendsto X l (𝓝 x)) (hi : Integrable y μ)
    (hb : ∀ᶠ i in l, X i ∈ Icc 0 y) (hy : x ∈ Icc 0 y) :
    Tendsto (fun i => ∫ a, |X i a - x a| ∂μ) l (𝓝 0) := by
  have hm (i) : AEStronglyMeasurable (fun a => |X i a - x a|) μ :=
    ((Lp.memLp (X i)).1.sub (Lp.memLp x).1).norm
  have he : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖|X i a - x a|‖ ≤ y a := by
    filter_upwards [hb] with i hit
    filter_upwards [(Lp.coeFn_nonneg _).mpr hit.1,(Lp.coeFn_le _ _).mpr hit.2,
      (Lp.coeFn_nonneg _).mpr hy.1,(Lp.coeFn_le _ _).mpr hy.2] with a ha hb' hc hd
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hc).trans hb',(sub_le_self _ ha).trans hd⟩
  have hh := dominated_l2 hx (F := fun i a => |X i a - x a|) (f := fun _ => 0)
    hi (Eventually.of_forall hm) he (fun s _ => ae_of_all _ fun a ha => by
      simpa only [sub_self,abs_zero] using (ha.sub_const (x a)).abs)
  simpa only [integral_zero] using hh

theorem dominated_test (hx : Tendsto X l (𝓝 x)) {G : ι → α → ℝ} {g : α → ℝ}
    (hi : Integrable B μ) (hm : ∀ᶠ i in l, AEStronglyMeasurable (G i) μ)
    (hb : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖X i a * G i a‖ ≤ B a)
    (hg : ∀ᵐ a ∂μ, Tendsto (fun i => G i a) l (𝓝 (g a))) :
    Tendsto (fun i => ∫ a, X i a * G i a ∂μ) l (𝓝 (∫ a, x a * g a ∂μ)) := by
  apply dominated_l2 hx hi _ hb
  · intro s hs
    filter_upwards [hg] with a ha
    exact fun h => h.mul (ha.comp hs)
  filter_upwards [hm] with i h
  exact (Lp.memLp (X i)).1.mul h

end FengWangKac.Boltzmann
