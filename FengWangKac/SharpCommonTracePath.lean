import FengWangKac.SharpCommonTraceEstimates

/-! # One continuous first marginal for the whole smoothed evolution -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

open HigherBernstein Common
namespace Common

variable {l L G H h p M T c r A B C : ℝ} {n : ℕ} {P : ℝ → Configuration n → ℝ}
variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {v : Velocity} {I : Word}

theorem trace_samples (d : PowerData l L G H u)
    (hu : ∀ v, ContinuousOn (fun t => u t v) (Ici 0)) (hn : 1 ≤ n)
    (hh : 0 < h) (hh' : h ≤ 1) (hb : (n:ℝ) * h^2 ≤ 1)
    (hp : 1 < p) (ha : AllPowers u T p M) (hP : IsWeakKacSolution P)
    (h₀ : P 0 =ᵐ[volume] tensorDensity (Sharp.smooth h (u 0))) :
    ∃ g, FirstRegular hn P g ∧ ∀ t ∈ Icc 0 T,
      ∃ x : TraceSample (lowerScale l L) (upperScale l L) G H (commonExponent l L p)
        (commonTail l L M), x.now.h = h ∧ x.now.f 0 = Sharp.smooth h (u t) ∧ x.g = g t := by
  have hs := d.smoothed hh hh' 1 one_pos
  obtain ⟨d₀,hr₀,he₀⟩ := trace_exists d hu hh hh' (le_refl (0:ℝ))
  have ht₀ := h₀
  rw [← he₀] at ht₀
  obtain ⟨g,hg,hc⟩ := d₀.first_regular hs.lower hs.upper hn hP ht₀
  refine ⟨g,hg,?_⟩
  intro t ht
  obtain ⟨d₁,hr₁,he₁⟩ := trace_exists d hu hh hh' ht.1
  have hw := transfer_law hs.lower hs.upper hn (d₀.profile 0) (d₀.smooth 0).continuous
    (d₁.profile 0) (d₁.smooth 0).continuous hP ht₀ ht.1
  obtain ⟨_,_,_,hx⟩ := (ha hn P hP).2 _ hh hh' hb h₀
  obtain ⟨hi,hm⟩ := hx.moments t ht
  rw [← he₁] at hi hm
  obtain ⟨hv,hw'⟩ := first_gaussian hn hp hs.lower hw.pair (d₁.profile 0) hi hm
    (hg.repr t ht.1)
  have hp' : ∀ v, 0 ≤ g t v := by
    refine everywhere_le (f := fun _ => 0) continuous_const (hg.smooth t ht.1).continuous ?_
    filter_upwards [(oneVelocity_data hn hw.pair (d₁.profile 0).toPositiveDensity).2.1,
      hg.repr t ht.1] with v hv he
    exact hv.trans_eq he.symm
  have hy := hc t ht.1 (fun v => g t v + d₁.f 0 v)
    ((hg.smooth t ht.1).continuous.add (d₁.smooth 0).continuous)
    (fun v => add_pos_of_nonneg_of_pos (hp' v) (d₁.pos 0 v))
    (fun v => le_add_of_nonneg_right (d₁.pos 0 v).le)
  exact ⟨⟨n,hn,d₀,by rwa [hr₀],d₁,hr₁.trans hr₀.symm,g t,hg.smooth t ht.1,hp',
    ⟨hv,hw'⟩,hy⟩,hr₁,he₁,rfl⟩

end Common

end FengWangKac.Sharp
